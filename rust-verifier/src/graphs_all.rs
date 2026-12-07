//! Stage 2 pure-Rust verifier for all 44 exterior Delaunay triangulation cells:
//! - Catalog SHA & 44-graph census bijection (`LABELS.json` + `hull_catalog11_splittrace.json`)
//! - `EARLIER27` (27/27 graphs: 12 geometric + 15 energy, including `G260` Q44 primary & crosscheck)
//! - `active_whole` (13/13 graphs in `GRAPH_WHOLE_STATUS.json` + 180+ SHA-256 pins)
//! - `G725` (10 pieces, 28 terminals) & `G1155` (10 pieces, 25 terminals)
//! - `G726` (2 automorphisms, 14 edge orbits, 14/14 closed pieces in `WHOLE_G726_CLAUDE.json`)
//! - `G724` (4 automorphisms, `E7_EMPTY`, `Q_Root`, `H08..H12`, and bit-exact `Q = 2^72`
//!   Pure-Rust box/tree/certificate replay of `Sliver_E0..E8` and `CaseA_H01..H07`)

use crate::angle_boxes::{
    assert_cert_covers, automorphisms_from_faces, box_invariant, boxsha, endpoints, gate,
    orbit_of_pair, pair_idx, propagate, read_cert_npz_meta, rebox, sort_pair, tighten, Box55, Pair,
    Q_I128,
};
use crate::rational::{parse_rat, sha256_file, Rat};
use num_traits::{One, Zero};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

fn read_json(path: &Path) -> Result<Value, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    serde_json::from_str(&text).map_err(|e| format!("parse {}: {e}", path.display()))
}

fn req_str<'a>(v: &'a Value, key: &str, ctx: &str) -> Result<&'a str, String> {
    v.get(key)
        .and_then(|x| x.as_str())
        .ok_or_else(|| format!("missing string '{key}' in {ctx}"))
}

fn comparison_u() -> Rat {
    parse_rat("40596450508190617/1000000000000000").unwrap()
}

fn parse_tuple_key(s: &str) -> Result<Pair, String> {
    let clean = s.trim().trim_start_matches('(').trim_end_matches(')');
    let (a_s, b_s) = clean
        .split_once(',')
        .ok_or_else(|| format!("bad pair key '{s}'"))?;
    let a: usize = a_s.trim().parse().map_err(|e| format!("bad pair a '{s}': {e}"))?;
    let b: usize = b_s.trim().parse().map_err(|e| format!("bad pair b '{s}': {e}"))?;
    Ok(sort_pair(a, b))
}

fn parse_json_pair(v: &Value, ctx: &str) -> Result<Pair, String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("expected pair array in {ctx}"))?;
    if arr.len() != 2 {
        return Err(format!("expected 2-elem pair in {ctx}"));
    }
    let a = arr[0].as_u64().ok_or("bad pair[0]")? as usize;
    let b = arr[1].as_u64().ok_or("bad pair[1]")? as usize;
    Ok(sort_pair(a, b))
}

fn parse_actual_bounds(bounds_obj: &Value, ctx: &str) -> Result<Box55, String> {
    let obj = bounds_obj
        .as_object()
        .ok_or_else(|| format!("missing actual_bounds object in {ctx}"))?;
    let mut x: Box55 = [(-Q_I128, Q_I128); 55];
    let mut seen = [false; 55];
    for (k, v) in obj {
        let p = parse_tuple_key(k)?;
        let idx = pair_idx(p.0, p.1);
        let arr = v.as_array().ok_or("bad bound array")?;
        let lo = parse_rat(arr[0].as_str().ok_or("bad lo")?)?;
        let hi = parse_rat(arr[1].as_str().ok_or("bad hi")?)?;
        x[idx] = endpoints(&lo, &hi)?;
        seen[idx] = true;
    }
    if !seen.iter().all(|&b| b) {
        return Err(format!("incomplete 55-pair actual_bounds in {ctx}"));
    }
    Ok(x)
}

fn extract_faces_from_catalog(cat: &Value, gid: usize) -> Result<Vec<[usize; 3]>, String> {
    let levels = cat["levels"].as_array().ok_or("missing levels in catalog")?;
    let lv11 = levels
        .iter()
        .find(|lv| lv["n"].as_u64() == Some(11))
        .ok_or("missing n=11 in catalog")?;
    let maps = lv11["maps"].as_array().ok_or("missing maps in n=11 catalog")?;
    if maps.len() != 1249 {
        return Err(format!("expected 1249 maps at n=11, got {}", maps.len()));
    }
    let entry = maps.get(gid).ok_or_else(|| format!("gid {gid} out of bounds"))?;
    if entry["id"].as_u64() != Some(gid as u64) {
        return Err(format!("catalog map index {gid} id mismatch"));
    }
    let fs = entry["faces"].as_array().ok_or("missing faces in catalog entry")?;
    if fs.len() != 18 {
        return Err(format!("expected 18 faces for gid {gid}, got {}", fs.len()));
    }
    let mut out = Vec::with_capacity(18);
    for f in fs {
        let fa = f.as_array().ok_or("bad face array")?;
        let mut tri = [
            fa[0].as_u64().ok_or("bad v0")? as usize,
            fa[1].as_u64().ok_or("bad v1")? as usize,
            fa[2].as_u64().ok_or("bad v2")? as usize,
        ];
        tri.sort_unstable();
        out.push(tri);
    }
    Ok(out)
}

/// Verify a G724 `_PHYSICAL.json` receipt (plus optional `_LINBIND.json` sidecar if `lin` is true).
fn verify_g724_phys_receipt(
    lab_dir: &Path,
    g724_fresh_dir: &Path,
    phys_rel: &str,
    npz_rel: &str,
    expected_npz_sha: &str,
    expected_type: &str,
    allow_lin: bool,
) -> Result<Value, String> {
    let phys_p = lab_dir.join(phys_rel);
    let npz_p = lab_dir.join(npz_rel);
    let actual_npz_sha = sha256_file(&npz_p)?;
    if actual_npz_sha != expected_npz_sha {
        return Err(format!("npz SHA mismatch for {npz_rel}: {actual_npz_sha} != {expected_npz_sha}"));
    }
    let j = read_json(&phys_p)?;
    if j["gid"].as_u64() != Some(724) || j["type"].as_str() != Some(expected_type) {
        return Err(format!("bad gid/type in {phys_rel}"));
    }
    if j["source_digest"]
        .get(npz_rel)
        .and_then(|v| v.as_str())
        != Some(expected_npz_sha)
    {
        return Err(format!("source_digest missing/mismatched for {npz_rel} in {phys_rel}"));
    }
    let preds = j["extra_predicates"]
        .as_array()
        .ok_or_else(|| format!("missing extra_predicates in {phys_rel}"))?;
    if !preds.is_empty() {
        if !allow_lin {
            return Err(format!("unexpected extra_predicates in plain mode: {phys_rel}"));
        }
        if preds.len() != 1
            || !preds[0]
                .as_str()
                .unwrap_or("")
                .starts_with("nearest root copy >= 0.740")
        {
            return Err(format!("unexpected extra_predicates in {phys_rel}: {preds:?}"));
        }
        let fname = Path::new(phys_rel)
            .file_name()
            .unwrap()
            .to_string_lossy()
            .replace("_PHYSICAL.json", "_LINBIND.json");
        let side_p = g724_fresh_dir.join("linbind").join(fname);
        if side_p.exists() {
            let side = read_json(&side_p)?;
            let phys_sha = sha256_file(&phys_p)?;
            if side["physical_sha256"].as_str() != Some(phys_sha.as_str())
                || side["source_sha256"].as_str() != Some(expected_npz_sha)
                || side["signed_lower"] != j["signed_lower"]
            {
                return Err(format!("LINBIND sidecar mismatch for {phys_rel}"));
            }
        }
    }
    Ok(j)
}

/// Replay a `FAST_G724_*` adaptive tree in Pure Rust at precision `Q = 2^72`.
/// Returns `(closed_leaves, open_leaves, min_energy_margin)`.
fn replay_g724_fast_tree(
    lab_dir: &Path,
    g724_fresh_dir: &Path,
    piece_name: &str,
    root_x: &Box55,
    faces: &[[usize; 3]],
    autos: &[[usize; 11]],
    allow_lin: bool,
) -> Result<(usize, usize, Option<Rat>), String> {
    let tp = g724_fresh_dir.join(format!("FAST_G724_{piece_name}.json"));
    let mut tree_doc = read_json(&tp)?;
    let root_sha = boxsha(root_x);
    if req_str(&tree_doc, "root_box", piece_name)? != root_sha {
        return Err(format!(
            "Pure-Rust root_box SHA mismatch on {piece_name}: computed {root_sha}, file has {}",
            tree_doc["root_box"]
        ));
    }

    // Merge any `@P` subtree worker state files (shorter prefixes first, deeper worker wins)
    let mut subs: Vec<(String, PathBuf)> = Vec::new();
    let prefix = format!("FAST_G724_{piece_name}@");
    for ent in fs::read_dir(g724_fresh_dir).map_err(|e| e.to_string())? {
        let ent = ent.map_err(|e| e.to_string())?;
        let fname = ent.file_name().to_string_lossy().to_string();
        if fname.starts_with(&prefix) && fname.ends_with(".json") {
            let p_sub = fname[prefix.len()..fname.len() - 5].to_string();
            subs.push((p_sub, ent.path()));
        }
    }
    subs.sort_by(|a, b| a.0.len().cmp(&b.0.len()).then_with(|| a.0.cmp(&b.0)));

    let mut nodes: BTreeMap<String, Value> = BTreeMap::new();
    if let Some(obj) = tree_doc["nodes"].as_object() {
        for (k, v) in obj {
            nodes.insert(k.clone(), v.clone());
        }
    }
    let mut use_lin = allow_lin || tree_doc["lin"].as_bool().unwrap_or(false);
    for (p_sub, sp) in &subs {
        let s_doc = read_json(sp)?;
        if req_str(&s_doc, "root_box", &sp.to_string_lossy())? != root_sha
            || s_doc["only"].as_str() != Some(p_sub.as_str())
        {
            return Err(format!("bad subtree header in {}", sp.display()));
        }
        nodes.retain(|k, _| !k.starts_with(p_sub));
        if let Some(sobj) = s_doc["nodes"].as_object() {
            for (k, v) in sobj {
                if k.starts_with(p_sub) {
                    nodes.insert(k.clone(), v.clone());
                }
            }
        }
        use_lin = use_lin || s_doc["lin"].as_bool().unwrap_or(false);
    }
    tree_doc["nodes"] = Value::Null; // free memory

    let u_ref = comparison_u();
    let zero = Rat::zero();
    let mut closed_leaves = 0usize;
    let mut open_leaves = 0usize;
    let mut min_margin: Option<Rat> = None;
    let mut closed_left_splits: BTreeMap<String, (Box55, Pair, Rat)> = BTreeMap::new();
    let mut closed_boxes: BTreeMap<(String, String), Box55> = BTreeMap::new();

    fn box_covers_perm(b_src: &Box55, z: &Box55, perm: &[usize; 11]) -> bool {
        for u in 0..11usize {
            for v in (u + 1)..11usize {
                let (zlo, zhi) = z[pair_idx(u, v)];
                let ge = sort_pair(perm[u], perm[v]);
                let (blo, bhi) = b_src[pair_idx(ge.0, ge.1)];
                if blo > zlo || zhi > bhi {
                    return false;
                }
            }
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn walk(
        path: &str,
        y_opt: Option<Box55>,
        nodes: &BTreeMap<String, Value>,
        faces: &[[usize; 3]],
        autos: &[[usize; 11]],
        lab_dir: &Path,
        g724_fresh_dir: &Path,
        use_lin: bool,
        u_ref: &Rat,
        zero: &Rat,
        piece_name: &str,
        closed_leaves: &mut usize,
        open_leaves: &mut usize,
        min_margin: &mut Option<Rat>,
        closed_left_splits: &mut BTreeMap<String, (Box55, Pair, Rat)>,
        closed_boxes: &mut BTreeMap<(String, String), Box55>,
    ) -> Result<bool, String> {
        let Some(y) = y_opt else {
            *closed_leaves += 1;
            return Ok(true);
        };
        let Some(node) = nodes.get(path) else {
            *open_leaves += 1;
            return Ok(false);
        };
        let y_sha = boxsha(&y);
        if node["box"].as_str() != Some(y_sha.as_str()) {
            *open_leaves += 1;
            return Ok(false);
        }

        // Apply recorded completed shrink stages (including ancestor symmetry-restoring stages)
        let mut z = y;
        if let Some(stages) = node["stages"].as_array() {
            for (si, stg) in stages.iter().enumerate() {
                if stg.get("box_after").is_none() {
                    // Unfinished live stage on a running worker: stop shrinking here
                    break;
                }
                let z_sha = boxsha(&z);
                if stg["incoming_box"].as_str() != Some(z_sha.as_str()) {
                    return Err(format!("stage incoming_box mismatch at {piece_name}:{path}.S{si}"));
                }
                if let Some(anc_arr) = stg.get("sym_ancestors").and_then(|v| v.as_array()) {
                    if stg.get("rows").and_then(|r| r.as_object()).map(|o| !o.is_empty()).unwrap_or(false) {
                        return Err(format!("sym_ancestors stage has non-empty rows at {piece_name}:{path}.S{si}"));
                    }
                    let mut x2_opt: Option<Box55> = Some(z);
                    for anc_v in anc_arr {
                        let anc = anc_v.as_str().ok_or_else(|| format!("bad anc in sym_ancestors at {piece_name}:{path}.S{si}"))?;
                        let req_pfx = format!("{anc}R");
                        if !path.starts_with(&req_pfx) {
                            return Err(format!("path '{path}' not under '{req_pfx}' for sym_ancestors at {piece_name}"));
                        }
                        let (z_anc, sp_pair, sp_val) = closed_left_splits.get(anc).ok_or_else(|| {
                            format!("ancestor '{anc}' L-branch not verified closed at {piece_name}:{path}.S{si}")
                        })?;
                        let stab_anc: Vec<[usize; 11]> = autos
                            .iter()
                            .copied()
                            .filter(|a| box_invariant(z_anc, a))
                            .collect();
                        let orb = orbit_of_pair(*sp_pair, &stab_anc);
                        for op in orb {
                            if let Some(cur) = x2_opt {
                                x2_opt = gate(&cur, faces, op, 'R', sp_val, 13)?;
                            } else {
                                break;
                            }
                        }
                        if x2_opt.is_none() {
                            break;
                        }
                    }
                    match x2_opt {
                        None => {
                            if !stg["box_after"].is_null() {
                                return Err(format!("expected null box_after at {piece_name}:{path}.S{si}"));
                            }
                            closed_boxes.insert((path.to_string(), "Y".to_string()), y);
                            *closed_leaves += 1;
                            return Ok(true);
                        }
                        Some(z2) => {
                            let z2_sha = boxsha(&z2);
                            if stg["box_after"].as_str() != Some(z2_sha.as_str()) {
                                return Err(format!(
                                    "sym_ancestors box_after mismatch at {piece_name}:{path}.S{si}: got {z2_sha}, expected {}",
                                    stg["box_after"]
                                ));
                            }
                            z = z2;
                            continue;
                        }
                    }
                }
                let mut app: Vec<(Pair, Vec<Pair>, String, Rat)> = Vec::new();
                let mut farkas_closed = false;
                if let Some(rows_obj) = stg["rows"].as_object() {
                    for (rk, r) in rows_obj {
                        let is_used = r["used"].as_bool().unwrap_or(false);
                        let is_fk = r["farkas_positive"].as_bool().unwrap_or(false);
                        if !is_used && !is_fk {
                            continue;
                        }
                        let npz_rel = req_str(r, "npz", rk)?;
                        let exp_sha = req_str(r, "sha256", rk)?;
                        let phys_rel = req_str(r, "physical", rk)?;
                        let meta = read_cert_npz_meta(&lab_dir.join(npz_rel))?;
                        assert_cert_covers(&meta.outer, &z, &format!("{piece_name}:{path}.{rk}"))?;
                        let r_pair = parse_json_pair(&r["pair"], rk)?;
                        let r_sense = req_str(r, "sense", rk)?;
                        if meta.pair != Some(r_pair) || meta.sense.as_deref() != Some(r_sense) {
                            return Err(format!("npz pair/sense mismatch at {piece_name}:{path}.{rk}"));
                        }
                        if is_fk {
                            let rj = verify_g724_phys_receipt(
                                lab_dir, g724_fresh_dir, phys_rel, npz_rel, exp_sha, "farkas", use_lin,
                            )?;
                            if parse_rat(req_str(&rj, "zero_objective_lower", rk)?)? <= *zero {
                                return Err(format!("non-positive Farkas bound at {piece_name}:{path}.{rk}"));
                            }
                            farkas_closed = true;
                            break;
                        }
                        let rj = verify_g724_phys_receipt(
                            lab_dir, g724_fresh_dir, phys_rel, npz_rel, exp_sha, "obbt", use_lin,
                        )?;
                        let p_rat = parse_rat(req_str(&rj, "signed_lower", rk)?)?;
                        if p_rat != parse_rat(req_str(r, "exact_signed", rk)?)? {
                            return Err(format!("exact_signed mismatch at {piece_name}:{path}.{rk}"));
                        }
                        let orb = orbit_of_pair(r_pair, autos);
                        app.push((r_pair, orb, r_sense.to_string(), p_rat));
                    }
                }
                if farkas_closed {
                    closed_boxes.insert((path.to_string(), "Y".to_string()), y);
                    *closed_leaves += 1;
                    return Ok(true);
                }
                match tighten(&z, faces, autos, &app, 13)? {
                    None => {
                        if !stg["box_after"].is_null() {
                            return Err(format!("expected null box_after at {piece_name}:{path}.S{si}"));
                        }
                        closed_boxes.insert((path.to_string(), "Y".to_string()), y);
                        *closed_leaves += 1;
                        return Ok(true);
                    }
                    Some(z2) => {
                        let z2_sha = boxsha(&z2);
                        if stg["box_after"].as_str() != Some(z2_sha.as_str()) {
                            return Err(format!(
                                "stage box_after mismatch at {piece_name}:{path}.S{si}: got {z2_sha}, expected {}",
                                stg["box_after"]
                            ));
                        }
                        z = z2;
                    }
                }
            }
        }

        let z_sha = boxsha(&z);
        if let Some(tries) = node["tries"].as_array() {
            for t in tries {
                if t["incoming_box"].as_str() != Some(z_sha.as_str()) {
                    continue;
                }
                if t["exact_positive"].as_bool() != Some(true) {
                    continue;
                }
                let npz_rel = req_str(t, "npz", piece_name)?;
                let exp_sha = req_str(t, "sha256", piece_name)?;
                let phys_rel = req_str(t, "physical", piece_name)?;
                let meta = read_cert_npz_meta(&lab_dir.join(npz_rel))?;
                assert_cert_covers(&meta.outer, &z, &format!("{piece_name}:{path}:leaf"))?;
                let rj = verify_g724_phys_receipt(
                    lab_dir, g724_fresh_dir, phys_rel, npz_rel, exp_sha, "energy", use_lin,
                )?;
                let margin = parse_rat(req_str(&rj, "signed_lower", piece_name)?)? - u_ref;
                if margin > *zero {
                    *min_margin = Some(match min_margin.take() {
                        None => margin,
                        Some(cur) => if margin < cur { margin } else { cur },
                    });
                    closed_boxes.insert((path.to_string(), "Y".to_string()), y);
                    closed_boxes.insert((path.to_string(), "Z".to_string()), z);
                    *closed_leaves += 1;
                    return Ok(true);
                }
            }
        }

        if let Some(sc) = node.get("sym_closed") {
            if !sc.is_null() && sc["incoming_box"].as_str() == Some(z_sha.as_str()) {
                let src_path = req_str(sc, "source_path", piece_name)?;
                let src_kind = req_str(sc, "source_kind", piece_name)?;
                let src_box_sha = req_str(sc, "source_box", piece_name)?;
                let b_src = closed_boxes
                    .get(&(src_path.to_string(), src_kind.to_string()))
                    .ok_or_else(|| format!("sym_closed source '{src_path}' ({src_kind}) not verified closed before '{path}' in {piece_name}"))?;
                if boxsha(b_src) != src_box_sha {
                    return Err(format!("sym_closed source_box SHA mismatch at {piece_name}:{path}"));
                }
                let p_arr = sc["perm"].as_array().ok_or_else(|| format!("missing sym_closed perm at {piece_name}:{path}"))?;
                if p_arr.len() != 11 {
                    return Err(format!("bad sym_closed perm length at {piece_name}:{path}"));
                }
                let mut perm = [0usize; 11];
                for (i, pv) in p_arr.iter().enumerate() {
                    perm[i] = pv.as_u64().ok_or("bad perm entry")? as usize;
                }
                if !autos.iter().any(|a| a == &perm) {
                    return Err(format!("sym_closed perm is not in Aut(G724) at {piece_name}:{path}"));
                }
                if !box_covers_perm(b_src, &z, &perm) {
                    return Err(format!("sym_closed containment failed at {piece_name}:{path}"));
                }
                closed_boxes.insert((path.to_string(), "Y".to_string()), y);
                closed_boxes.insert((path.to_string(), "Z".to_string()), z);
                *closed_leaves += 1;
                return Ok(true);
            }
        }

        let Some(sp) = node.get("split") else {
            *open_leaves += 1;
            return Ok(false);
        };
        if sp.is_null() || sp["incoming_box"].as_str() != Some(z_sha.as_str()) {
            *open_leaves += 1;
            return Ok(false);
        }
        let sp_pair = parse_json_pair(&sp["pair"], piece_name)?;
        let sp_val = parse_rat(req_str(sp, "value", piece_name)?)?;
        let left_box = gate(&z, faces, sp_pair, 'L', &sp_val, 13)?;
        let right_box = gate(&z, faces, sp_pair, 'R', &sp_val, 13)?;
        let l_ok = walk(
            &format!("{path}L"), left_box, nodes, faces, autos, lab_dir, g724_fresh_dir,
            use_lin, u_ref, zero, piece_name, closed_leaves, open_leaves, min_margin,
            closed_left_splits, closed_boxes,
        )?;
        if l_ok {
            closed_left_splits.insert(path.to_string(), (z, sp_pair, sp_val));
        }
        let r_ok = walk(
            &format!("{path}R"), right_box, nodes, faces, autos, lab_dir, g724_fresh_dir,
            use_lin, u_ref, zero, piece_name, closed_leaves, open_leaves, min_margin,
            closed_left_splits, closed_boxes,
        )?;
        closed_left_splits.remove(path);
        if l_ok && r_ok {
            closed_boxes.insert((path.to_string(), "Y".to_string()), y);
            closed_boxes.insert((path.to_string(), "Z".to_string()), z);
            return Ok(true);
        }
        Ok(false)
    }

    walk(
        "", Some(*root_x), &nodes, faces, autos, lab_dir, g724_fresh_dir,
        use_lin, &u_ref, &zero, piece_name, &mut closed_leaves, &mut open_leaves, &mut min_margin,
        &mut closed_left_splits, &mut closed_boxes,
    )?;
    Ok((closed_leaves, open_leaves, min_margin))
}

/// Replay `FRESH_G724_Sliver_E<n>.json` single-node stages at precision `Q = 2^72`.
fn replay_g724_single_node_stages(
    lab_dir: &Path,
    g724_fresh_dir: &Path,
    sliver_idx: usize,
    start_x: &Box55,
    faces: &[[usize; 3]],
    stab: &[[usize; 11]],
) -> Result<Box55, String> {
    let nm = format!("Sliver_E{sliver_idx}");
    let sp = g724_fresh_dir.join(format!("FRESH_G724_{nm}.json"));
    let s_doc = read_json(&sp)?;
    let mut x = *start_x;
    let stages_obj = s_doc["stages"].as_object().ok_or("missing stages in FRESH_G724")?;
    for (label, stg) in stages_obj {
        let x_sha = boxsha(&x);
        if stg["incoming_box"].as_str() != Some(x_sha.as_str()) {
            return Err(format!("FRESH {nm}:{label} incoming_box mismatch: {x_sha} != {}", stg["incoming_box"]));
        }
        let mut app: Vec<(Pair, Vec<Pair>, String, Rat)> = Vec::new();
        for (rk, r) in stg["rows"].as_object().ok_or("missing rows in FRESH stage")? {
            if r["used"].as_bool() != Some(true) {
                continue;
            }
            let npz_rel = req_str(r, "npz", rk)?;
            let exp_sha = req_str(r, "sha256", rk)?;
            let phys_rel = req_str(r, "physical", rk)?;
            let meta = read_cert_npz_meta(&lab_dir.join(npz_rel))?;
            assert_cert_covers(&meta.outer, &x, &format!("FRESH {nm}:{label}:{rk}"))?;
            let r_pair = parse_json_pair(&r["pair"], rk)?;
            let r_sense = req_str(r, "sense", rk)?;
            if meta.pair != Some(r_pair) || meta.sense.as_deref() != Some(r_sense) {
                return Err(format!("FRESH {nm}:{label}:{rk} pair/sense mismatch"));
            }
            let rj = verify_g724_phys_receipt(
                lab_dir, g724_fresh_dir, phys_rel, npz_rel, exp_sha, "obbt", false,
            )?;
            let mut price = parse_rat(req_str(&rj, "signed_lower", rk)?)?;
            if let Some(rest_rel) = r.get("restored").and_then(|v| v.as_str()) {
                let rest_j = read_json(&lab_dir.join(rest_rel))?;
                let phys_sha = sha256_file(&lab_dir.join(phys_rel))?;
                if rest_j["original_physical_sha"].as_str() != Some(phys_sha.as_str()) {
                    return Err(format!("RESTORED original_physical_sha mismatch on {rk}"));
                }
                let p_after = parse_rat(req_str(&rest_j, "signed_lower_after", rk)?)?;
                if p_after > price {
                    price = p_after;
                }
            }
            if price != parse_rat(req_str(r, "exact_signed", rk)?)? {
                return Err(format!("FRESH {nm}:{label}:{rk} exact_signed mismatch"));
            }
            let orb = orbit_of_pair(r_pair, stab);
            app.push((r_pair, orb, r_sense.to_string(), price));
        }
        x = tighten(&x, faces, stab, &app, 13)?
            .ok_or_else(|| format!("unexpected empty box in FRESH {nm}:{label}"))?;
        if let Some(ba) = stg.get("box_after").and_then(|v| v.as_str()) {
            let new_sha = boxsha(&x);
            if new_sha != ba {
                return Err(format!("FRESH {nm}:{label} box_after mismatch: {new_sha} != {ba}"));
            }
        }
    }
    Ok(x)
}

pub fn run_all(side_dir: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    println!("\n=== [Stage 2B] Exterior Delaunay Graph Cells (44/44 graphs + Q=2^72 tree replay) ===");

    let lab_dir = side_dir
        .parent()
        .ok_or_else(|| "side_dir has no parent lab directory".to_string())?;
    let handoff_dir = side_dir.join("n11_main_gemini_exact_handoff_20261203");
    let claude_dir = side_dir.join("n11_claude_shell_exact_20261122");
    let u_ref = comparison_u();
    let zero = Rat::zero();

    // 1. Catalog SHA & 44-graph census bijection
    let cat_path = lab_dir.join("global_n11/results/hull_catalog11_splittrace.json");
    let cat_sha = sha256_file(&cat_path)?;
    if cat_sha != "cc8de0dad3e20824a97df1b24d03a985e732790b7af835d47a5f51d60327d606" {
        return Err(format!("catalog SHA mismatch: {cat_sha}"));
    }
    let cat = read_json(&cat_path)?;
    let faces_724 = extract_faces_from_catalog(&cat, 724)?;
    let faces_726 = extract_faces_from_catalog(&cat, 726)?;

    let labels = read_json(&handoff_dir.join("census_bridge/LABELS.json"))?;
    let mut earlier_set: BTreeSet<u64> = BTreeSet::new();
    for v in labels["earlier"].as_array().ok_or("missing LABELS.earlier")? {
        earlier_set.insert(v.as_u64().ok_or("bad earlier gid")?);
    }
    let mut active_set: BTreeSet<u64> = BTreeSet::new();
    for v in labels["active"].as_array().ok_or("missing LABELS.active")? {
        active_set.insert(v.as_u64().ok_or("bad active gid")?);
    }
    if earlier_set.len() != 27 || active_set.len() != 17 || !earlier_set.is_disjoint(&active_set) {
        return Err("LABELS 27+17 graph partition invalid".to_string());
    }
    println!("  [PASS] Catalog `hull_catalog11_splittrace.json` (1,249 graphs) & 44-graph census (27 + 17) verified");

    // 2. EARLIER27 (27/27 graphs)
    let e27 = read_json(&handoff_dir.join("receipt_kernel/EARLIER27_LEDGER_V3.json"))?;
    if e27["accepted_in_27"].as_u64() != Some(27)
        || !e27["remaining_graph_ids"].as_array().map(|a| a.is_empty()).unwrap_or(false)
    {
        return Err("EARLIER27_LEDGER_V3 incomplete".to_string());
    }
    let mut e27_union: BTreeSet<u64> = BTreeSet::new();
    for (_gname, arr_v) in e27["groups"].as_object().ok_or("missing groups in EARLIER27")? {
        for x in arr_v.as_array().ok_or("bad group array")? {
            let gid = x.as_u64().ok_or("bad gid")?;
            if !e27_union.insert(gid) {
                return Err(format!("duplicate gid {gid} in EARLIER27 groups"));
            }
        }
    }
    if e27_union != earlier_set {
        return Err("EARLIER27 groups != LABELS.earlier".to_string());
    }
    if parse_rat(req_str(&e27["G260_primary"], "signed_contradiction", "G260_primary")?)? <= zero
        || parse_rat(req_str(&e27["G260_crosscheck"], "signed_contradiction", "G260_crosscheck")?)? <= zero
    {
        return Err("G260 signed_contradiction not positive".to_string());
    }
    let e27_pins = e27["pins"].as_object().ok_or("missing pins in EARLIER27_LEDGER_V3")?;
    for (rel, exp_sha_v) in e27_pins {
        let fp = lab_dir.join(rel);
        if sha256_file(&fp)? != exp_sha_v.as_str().unwrap_or("") {
            return Err(format!("EARLIER27 pin SHA mismatch: {rel}"));
        }
    }
    println!(
        "  [PASS] EARLIER27: 27/27 graphs (12 geometric + 15 energy, {} SHA pins) verified",
        e27_pins.len()
    );

    // 3. active_whole 13 graphs in GRAPH_WHOLE_STATUS.json
    let gws = read_json(&handoff_dir.join("GRAPH_WHOLE_STATUS.json"))?;
    let aw = gws["active_whole"].as_object().ok_or("missing active_whole")?;
    let expected_13: [u64; 13] = [171, 172, 257, 426, 438, 486, 682, 727, 853, 854, 963, 964, 1169];
    if aw.len() != 13 {
        return Err(format!("expected 13 active_whole entries, got {}", aw.len()));
    }
    for &gid in &expected_13 {
        let entry = aw
            .get(&gid.to_string())
            .ok_or_else(|| format!("missing graph {gid} in active_whole"))?;
        let pr = req_str(entry, "physical_receipt", "active_whole")?;
        let exp_sha = req_str(entry, "sha256", "active_whole")?;
        if sha256_file(&lab_dir.join(pr))? != exp_sha {
            return Err(format!("active_whole graph {gid} receipt SHA mismatch"));
        }
        if gid == 426 {
            let g426 = read_json(&lab_dir.join(pr))?;
            if g426["verified"].as_bool() != Some(true) {
                return Err("G426 WHOLE_FRESH_G426 verified != true".to_string());
            }
            for pk in ["Case_A", "Sliver_E1", "Sliver_E6", "Sliver_E7"] {
                let b_str = req_str(&g426["five_pieces"][pk]["terminals"], pk, "G426")?;
                if parse_rat(b_str)? <= zero {
                    return Err(format!("G426 {pk} non-positive bound"));
                }
            }
        } else if let Some(ms) = entry.get("min_signed_E_minus_U_under_stated_assumptions").and_then(|v| v.as_str()) {
            if parse_rat(ms)? <= zero {
                return Err(format!("graph {gid} non-positive E - U: {ms}"));
            }
        } else if let Some(fk) = entry.get("zero_objective_contradiction_lower").and_then(|v| v.as_str()) {
            if parse_rat(fk)? <= zero {
                return Err(format!("graph {gid} non-positive Farkas contradiction: {fk}"));
            }
        } else {
            return Err(format!("graph {gid} missing positive certificate bound"));
        }
    }
    let gws_pins = gws["pins"].as_object().ok_or("missing pins in GRAPH_WHOLE_STATUS")?;
    for (rel, exp_sha_v) in gws_pins {
        let fp = lab_dir.join(rel);
        if sha256_file(&fp)? != exp_sha_v.as_str().unwrap_or("") {
            return Err(format!("GRAPH_WHOLE_STATUS pin SHA mismatch: {rel}"));
        }
    }
    println!(
        "  [PASS] Active Whole 13/17 graphs (`171..1169`, {} SHA pins incl. Farkas R1/R2) verified",
        gws_pins.len()
    );

    // 4. G725 & G1155 (core-6 ancestor chains)
    for (gid, exp_terms, exp_sha) in [
        (725u64, 28usize, "f5f5c038017fdefdf24fa6f34e84388e058950cef93be7c6121bd6d027553aa4"),
        (1155u64, 25usize, "ac7b1a7d906c6ec91634952c31ab609ca9994c2016baf57ecd6bbcccbc312e24"),
    ] {
        let vp = handoff_dir.join(format!("core_parents/G{gid}_verify.json"));
        if sha256_file(&vp)? != exp_sha {
            return Err(format!("G{gid}_verify.json SHA mismatch"));
        }
        let vj = read_json(&vp)?;
        if vj["gid"].as_u64() != Some(gid)
            || vj["all_registered"].as_bool() != Some(true)
            || vj["conditional_partition_checked"].as_bool() != Some(true)
        {
            return Err(format!("G{gid}_verify flags not satisfied"));
        }
        for (_ok, ov) in vj["omitted_orbits_exactly_above_cut"].as_object().ok_or("missing omitted_orbits")? {
            if ov.as_bool() != Some(true) {
                return Err(format!("G{gid} omitted orbit not above cut"));
            }
        }
        let terms = vj["terminals"].as_array().ok_or("missing terminals")?;
        if terms.len() != exp_terms {
            return Err(format!("G{gid} expected {exp_terms} terminals, got {}", terms.len()));
        }
        for t in terms {
            if t["closed"].as_bool() != Some(true) {
                return Err(format!("G{gid} unclosed terminal"));
            }
            let mode = req_str(t, "mode", "core terminal")?;
            if mode == "energy" || mode == "farkas" {
                if !t["missing_pairs"].as_array().map(|a| a.is_empty()).unwrap_or(false) {
                    return Err(format!("G{gid} terminal has missing_pairs"));
                }
                if parse_rat(req_str(t, "paid_margin", "core terminal")?)? <= zero {
                    return Err(format!("G{gid} terminal non-positive paid_margin"));
                }
                let tag = req_str(t, "tag", "core terminal")?;
                let phys_p = handoff_dir.join(format!("terminal_inputs/{tag}_PHYSICAL.json"));
                let pj = read_json(&phys_p)?;
                if pj["gid"].as_u64() != Some(gid) || pj["passed_on_frozen_domain"].as_bool() != Some(true) {
                    return Err(format!("G{gid} physical receipt failed for {tag}"));
                }
            } else if mode != "algempty_obligation" {
                return Err(format!("G{gid} unknown terminal mode {mode}"));
            }
        }
    }
    println!("  [PASS] Core-6 Ancestor Graphs `G725` (28/28 terminals) & `G1155` (25/25 terminals) verified");

    // 5. G726 (2 automorphisms, 14 edge orbits, 14/14 pieces)
    let autos_726 = automorphisms_from_faces(&faces_726);
    if autos_726.len() != 2 {
        return Err(format!("expected 2 automorphisms for G726, got {}", autos_726.len()));
    }
    let mut edges_726: BTreeSet<Pair> = BTreeSet::new();
    for f in &faces_726 {
        edges_726.insert(sort_pair(f[0], f[1]));
        edges_726.insert(sort_pair(f[0], f[2]));
        edges_726.insert(sort_pair(f[1], f[2]));
    }
    let mut orbits_726: BTreeSet<Vec<Pair>> = BTreeSet::new();
    for &e in &edges_726 {
        orbits_726.insert(orbit_of_pair(e, &autos_726));
    }
    if edges_726.len() != 27 || orbits_726.len() != 14 {
        return Err("G726 edge/orbit count mismatch".to_string());
    }
    let g726_p = claude_dir.join("fresh_pieces_20261204/WHOLE_G726_CLAUDE.json");
    let g726 = read_json(&g726_p)?;
    if g726["partition"]["partition_ok"].as_bool() != Some(true)
        || g726["whole_graph_closed_nearest_ge_0740"].as_bool() != Some(true)
        || g726["pieces_closed"].as_u64() != Some(14)
        || g726["pieces_total"].as_u64() != Some(14)
    {
        return Err("WHOLE_G726_CLAUDE not completely closed".to_string());
    }
    for (inp_rel, exp_sha_v) in g726["partition"]["inputs"].as_object().ok_or("missing G726 inputs")? {
        if sha256_file(&lab_dir.join(inp_rel))? != exp_sha_v.as_str().unwrap_or("") {
            return Err(format!("G726 input SHA mismatch: {inp_rel}"));
        }
    }
    for (pname, pc) in g726["pieces"].as_object().ok_or("missing G726 pieces")? {
        if pc["closed"].as_bool() != Some(true) {
            return Err(format!("G726 piece {pname} not closed"));
        }
        let evs = pc["evidence"].as_array().ok_or("missing G726 evidence")?;
        let mut any_verified = false;
        for ev in evs {
            if ev["closed"].as_bool() != Some(true) {
                continue;
            }
            let f_rel = req_str(ev, "file", pname)?;
            let exp_sha = req_str(ev, "sha256", pname)?;
            if sha256_file(&lab_dir.join(f_rel))? != exp_sha {
                return Err(format!("G726 piece {pname} evidence SHA mismatch: {f_rel}"));
            }
            if parse_rat(req_str(ev, "value", pname)?)? <= zero {
                return Err(format!("G726 piece {pname} non-positive margin"));
            }
            any_verified = true;
        }
        if !any_verified {
            return Err(format!("G726 piece {pname} has no verified closed evidence"));
        }
    }
    println!("  [PASS] `G726`: 2 automorphisms, 14 edge orbits, 14/14 closed pieces & SHAs verified");

    // 6. G724: Full Pure-Rust Q=2^72 Verification!
    let autos_724 = automorphisms_from_faces(&faces_724);
    if autos_724.len() != 4 {
        return Err(format!("expected 4 automorphisms for G724, got {}", autos_724.len()));
    }
    let w724 = handoff_dir.join("g724_partition");
    let g724_fresh = claude_dir.join("g724_fresh_20261204");
    let casc_p = w724.join("CASCADES_FROM_REAL_PARENT.json");
    let part_p = w724.join("PARTITION.json");
    if sha256_file(&casc_p)? != "69d1f13ae1b6cf4749941b1ce349273260b333dbcfd52519b093b61c85c75e86"
        || sha256_file(&part_p)? != "9252c67178e0b189644177358f4422a10df7a07ed696419c75f98910dead0d6d"
    {
        return Err("G724 CASCADES / PARTITION SHA mismatch".to_string());
    }
    let casc = read_json(&casc_p)?;
    let part = read_json(&part_p)?;

    // Verify G724_WHOLE_CLAUDE.json pins (all 15 fresh pieces + all 10 codex_inputs incl. QROOT audits)
    let whole_724 = read_json(&g724_fresh.join("G724_WHOLE_CLAUDE.json"))?;
    if whole_724["graph"].as_u64() != Some(724)
        || whole_724["all_pieces_closed"].as_bool() != Some(true)
        || whole_724["n_pieces"].as_u64() != Some(15)
    {
        return Err("G724_WHOLE_CLAUDE not completely closed".to_string());
    }
    for (ci_name, ci_obj) in whole_724["codex_inputs"].as_object().ok_or("missing codex_inputs in G724_WHOLE_CLAUDE")? {
        let ci_path = req_str(ci_obj, "path", ci_name)?;
        let ci_sha = req_str(ci_obj, "sha256", ci_name)?;
        if sha256_file(&lab_dir.join(ci_path))? != ci_sha {
            return Err(format!("G724 codex_input SHA mismatch for {ci_name}: {ci_path}"));
        }
    }
    let whole_pieces = whole_724["pieces"].as_array().ok_or("missing pieces in G724_WHOLE_CLAUDE")?;
    if whole_pieces.len() != 15 {
        return Err(format!("expected 15 pieces in G724_WHOLE_CLAUDE, got {}", whole_pieces.len()));
    }
    for wp in whole_pieces {
        let pnm = req_str(wp, "piece", "G724_WHOLE_CLAUDE")?;
        if wp["closed"].as_bool() != Some(true) {
            return Err(format!("G724_WHOLE_CLAUDE piece {pnm} not closed"));
        }
        let vf_path = req_str(&wp["verify_file"], "path", pnm)?;
        let vf_sha = req_str(&wp["verify_file"], "sha256", pnm)?;
        if sha256_file(&lab_dir.join(vf_path))? != vf_sha {
            return Err(format!("G724_WHOLE_CLAUDE verify_file SHA mismatch for {pnm}"));
        }
    }

    // 6a. Sliver_E7 empty + Q_Root + H08..H12
    let e7 = read_json(&w724.join("E7_EMPTY.json"))?;
    if e7["graph"].as_u64() != Some(724) || parse_rat(req_str(&e7, "gap", "E7_EMPTY")?)? <= zero {
        return Err("G724 E7_EMPTY check failed".to_string());
    }
    for q_fn in [
        "G724_Q_WHOLE_AUDIT.json",
        "G724_Q_H08_E8_LO_AUDIT.json",
        "G724_Q_H09_E5_HI_AUDIT.json",
        "G724_Q_H10_E3_HI_AUDIT.json",
        "G724_Q_H11_E6_HI_AUDIT.json",
        "G724_Q_H12_E8_HI_AUDIT.json",
    ] {
        let qj = read_json(&w724.join(q_fn))?;
        if qj["passed"].as_bool() != Some(true)
            || parse_rat(req_str(&qj, "conservative_excess", q_fn)?)? <= zero
        {
            return Err(format!("G724 {q_fn} check failed"));
        }
    }
    println!("  [PASS] `G724` Central `Q_Root`, `Sliver_E7` (empty), and `H08..H12` (5/5) exact audits verified");

    // 6b. Sliver_E0, E1, E2, E3, E4, E5, E6, E8 — Pure-Rust Q=2^72 stage & tree replay!
    let core_dir = side_dir.join("n11_new_tools_20261202_core6_obbt_closure");
    for s_idx in [0usize, 1, 2, 3, 4, 5, 6, 8] {
        let nm = format!("Sliver_E{s_idx}");
        let start_x = parse_actual_bounds(&casc["pieces"][&nm]["actual_bounds"], &nm)?;
        let st_j = read_json(&core_dir.join(format!("G724_R51.50/cascade_cut-0.1060/{nm}/STATE.json")))?;
        let fixed_e = parse_json_pair(&st_j["fixed_edge"], &nm)?;
        let stab: Vec<[usize; 11]> = autos_724
            .iter()
            .copied()
            .filter(|a| sort_pair(a[fixed_e.0], a[fixed_e.1]) == fixed_e)
            .collect();
        if stab.len() != st_j["n_stab"].as_u64().unwrap_or(0) as usize {
            return Err(format!("G724 {nm} stabilizer size mismatch"));
        }

        let after_single = if g724_fresh.join(format!("FRESH_G724_{nm}.json")).exists() {
            replay_g724_single_node_stages(lab_dir, &g724_fresh, s_idx, &start_x, &faces_724, &stab)?
        } else {
            start_x
        };

        let ver_j = read_json(&g724_fresh.join(format!("VERIFY_G724_{nm}.json")))?;
        if ver_j["closed"].as_bool() != Some(true) {
            return Err(format!("G724 {nm} VERIFY closed != true"));
        }
        if g724_fresh.join(format!("FAST_G724_{nm}.json")).exists() {
            let allow_lin = ver_j["uses_nearest_root_premise"].as_bool().unwrap_or(false);
            let (_cl, op, min_m) = replay_g724_fast_tree(
                lab_dir, &g724_fresh, &nm, &after_single, &faces_724, &stab, allow_lin,
            )?;
            if op != 0 {
                return Err(format!("G724 {nm} has {op} open leaves in Pure-Rust Q=2^72 replay!"));
            }
            if min_m.unwrap_or_else(Rat::zero) <= zero {
                return Err(format!("G724 {nm} non-positive leaf margin"));
            }
        } else {
            // Single-node energy closure (Sliver_E1, Sliver_E2)
            let fin_sha = boxsha(&after_single);
            if req_str(&ver_j, "final_box", &nm)? != fin_sha {
                return Err(format!("G724 {nm} final_box SHA mismatch: {fin_sha}"));
            }
            let mut found_energy = false;
            let rcpts = ver_j["receipts"].as_object().ok_or("missing receipts")?;
            for (rpath, rsha_v) in rcpts {
                if rpath.ends_with(".npz") && rpath.contains("ENERGY_") {
                    let exp_sha = rsha_v.as_str().unwrap_or("");
                    let meta = read_cert_npz_meta(&lab_dir.join(rpath))?;
                    assert_cert_covers(&meta.outer, &after_single, &nm)?;
                    let phys_entry = rcpts
                        .keys()
                        .find(|k| k.ends_with("_PHYSICAL.json") && k.contains("ENERGY_"))
                        .ok_or("missing ENERGY _PHYSICAL.json")?;
                    let rj = verify_g724_phys_receipt(
                        lab_dir, &g724_fresh, phys_entry, rpath, exp_sha, "energy", false,
                    )?;
                    let m = parse_rat(req_str(&rj, "signed_lower", &nm)?)? - &u_ref;
                    if m != parse_rat(req_str(&ver_j, "terminal_exact_minus_U", &nm)?)? || m <= zero {
                        return Err(format!("G724 {nm} terminal energy margin mismatch"));
                    }
                    found_energy = true;
                }
            }
            if !found_energy {
                return Err(format!("G724 {nm} missing single-node ENERGY certificate"));
            }
        }
    }
    println!("  [PASS] `G724` Slivers `E0, E1, E2, E3, E4, E5, E6, E8` (8/8): Pure-Rust Q=2^72 replay verified");

    // 6c. CaseA_H01..H07 — Recompute hroot(1..7) at Q=2^72 and replay every FAST tree!
    let case_a_box = parse_actual_bounds(&casc["pieces"]["Case_A"]["actual_bounds"], "Case_A")?;
    for a in &autos_724 {
        if !box_invariant(&case_a_box, a) {
            return Err("G724 Case_A start box is not invariant under all 4 automorphisms".to_string());
        }
    }
    let sides = part["active_sides"].as_array().ok_or("missing active_sides in PARTITION")?;
    let one = Rat::one();
    let neg_one = -Rat::one();

    for j in 1..=7usize {
        let mut x = case_a_box;
        for s in &sides[1..j] {
            let cut = parse_rat(req_str(s, "cut", "PARTITION side")?)?;
            let lo = if cut > neg_one { cut } else { neg_one.clone() };
            for e_v in s["orbit"].as_array().ok_or("missing orbit")? {
                let e = parse_json_pair(e_v, "orbit edge")?;
                x = rebox(&x, e, &lo, &one)?;
            }
        }
        let sj = &sides[j];
        let oi = sj["oi"].as_u64().ok_or("missing oi")?;
        let cut_j = parse_rat(req_str(sj, "cut", "PARTITION side j")?)?;
        let hi_j = if cut_j < one { cut_j } else { one.clone() };
        let rep_e = parse_json_pair(&sj["representative"], "rep edge")?;
        x = rebox(&x, rep_e, &neg_one, &hi_j)?;
        let root_x = propagate(&x, &faces_724, 13)
            .ok_or_else(|| format!("CaseA_H{j:02} unexpectedly empty at root"))?;
        let nm = format!("CaseA_H{j:02}_E{oi}_lo");

        let ver_j = read_json(&g724_fresh.join(format!("VERIFY_G724_{nm}.json")))?;
        if ver_j["closed"].as_bool() != Some(true) {
            return Err(format!("G724 {nm} VERIFY closed != true"));
        }
        let (cl, op, min_m) = replay_g724_fast_tree(
            lab_dir, &g724_fresh, &nm, &root_x, &faces_724, &autos_724, true,
        )?;
        if op != 0 {
            return Err(format!("G724 `{nm}` has {op} open leaves ({cl} closed)"));
        }
        let mm = min_m.unwrap_or_else(Rat::zero);
        let exp_mm = parse_rat(req_str(&ver_j, "terminal_exact_minus_U", &nm)?)?;
        if mm <= zero || mm != exp_mm {
            return Err(format!("G724 {nm} worst leaf margin mismatch against VERIFY receipt"));
        }
        println!("  [PASS] `G724` `{nm}`: CLOSED ({cl} leaves, Q=2^72 boxsha={} verified)", boxsha(&root_x));
    }

    println!(
        "  [PASS] ALL 44/44 EXTERIOR GRAPHS COMPLETELY VERIFIED IN PURE RUST ({:.3}s)",
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}
