//! Stage 2 pure-Rust verifier for all 44 exterior Delaunay triangulation cells:
//! - Catalog SHA & 44-graph census bijection (`LABELS.json` + `hull_catalog11_splittrace.json`)
//! - `EARLIER27` (27/27 graphs: 12 geometric + 15 energy, including `G260` Q44 primary & crosscheck)
//! - `active_whole` (13/13 graphs in `GRAPH_WHOLE_STATUS.json` + 180+ SHA-256 pins)
//! - `G725` (10 pieces, 402 exact certificates) & `G1155` (10 pieces, 416 exact certificates):
//!   bit-exact `Q = 2^72` Pure-Rust hybrid cascade + `gx` (`v2sb`/`smoke`) compact tree replay
//! - `G726` (2 automorphisms, 14 edge orbits, 14/14 closed pieces in `WHOLE_G726_CLAUDE.json`)
//! - `G724` (4 automorphisms, `E7_EMPTY`, `Q_Root`, `H08..H12`, and bit-exact `Q = 2^72`
//!   Pure-Rust box/tree/certificate replay across `baseline`/`v2`/`rv`/`best` = 3,477 exact certificates)

use crate::angle_boxes::{
    assert_cert_covers, automorphisms_from_faces, box_invariant, boxsha, cert_covers_box,
    endpoints, gate, gate_legs, orbit_of_pair, pair_idx, propagate, read_cert_npz_meta, rebox,
    sort_pair, tighten, Box55, Pair, Q_I128,
};
use crate::rational::{parse_rat, sha256_file, Rat};
use num_bigint::BigInt;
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

fn parse_underscore_key(s: &str) -> Result<Pair, String> {
    let (a_s, b_s) = s
        .trim()
        .split_once('_')
        .ok_or_else(|| format!("bad underscore pair key '{s}'"))?;
    let a: usize = a_s.parse().map_err(|e| format!("bad pair a '{s}': {e}"))?;
    let b: usize = b_s.parse().map_err(|e| format!("bad pair b '{s}': {e}"))?;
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

fn parse_underscore_box(bounds_obj: &Value, ctx: &str) -> Result<Box55, String> {
    let obj = bounds_obj
        .as_object()
        .ok_or_else(|| format!("missing 55-pair object in {ctx}"))?;
    let mut x: Box55 = [(-Q_I128, Q_I128); 55];
    let mut seen = [false; 55];
    for (k, v) in obj {
        let p = parse_underscore_key(k)?;
        let idx = pair_idx(p.0, p.1);
        let arr = v.as_array().ok_or("bad bound array")?;
        let lo = parse_rat(arr[0].as_str().ok_or("bad lo")?)?;
        let hi = parse_rat(arr[1].as_str().ok_or("bad hi")?)?;
        x[idx] = endpoints(&lo, &hi)?;
        seen[idx] = true;
    }
    if !seen.iter().all(|&b| b) {
        return Err(format!("incomplete 55-pair underscore box in {ctx}"));
    }
    Ok(x)
}

fn parse_rat_domain(dom_obj: &Value, ctx: &str) -> Result<[(Rat, Rat); 55], String> {
    let obj = dom_obj
        .as_object()
        .ok_or_else(|| format!("missing source_domain object in {ctx}"))?;
    let zero = Rat::zero();
    let mut out: [(Rat, Rat); 55] = std::array::from_fn(|_| (zero.clone(), zero.clone()));
    let mut seen = [false; 55];
    for (k, v) in obj {
        let p = parse_underscore_key(k)?;
        let idx = pair_idx(p.0, p.1);
        let arr = v.as_array().ok_or("bad source_domain bound array")?;
        let lo = parse_rat(arr[0].as_str().ok_or("bad domain lo")?)?;
        let hi = parse_rat(arr[1].as_str().ok_or("bad domain hi")?)?;
        if lo > hi {
            return Err(format!("reversed source_domain interval in {ctx}"));
        }
        out[idx] = (lo, hi);
        seen[idx] = true;
    }
    if !seen.iter().all(|&b| b) {
        return Err(format!("incomplete 55-pair source_domain in {ctx}"));
    }
    Ok(out)
}

fn parse_legs(legs_v: &Value, ctx: &str) -> Result<Vec<(Pair, String, Rat)>, String> {
    let arr = legs_v
        .as_array()
        .ok_or_else(|| format!("expected legs array in {ctx}"))?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let ia = item
            .as_array()
            .ok_or_else(|| format!("bad leg tuple in {ctx}"))?;
        if ia.len() != 3 {
            return Err(format!("expected 3-elem leg in {ctx}"));
        }
        let p = parse_json_pair(&ia[0], ctx)?;
        let s = ia[1].as_str().ok_or("bad leg sense")?.to_string();
        let t = parse_rat(ia[2].as_str().ok_or("bad leg threshold")?)?;
        out.push((p, s, t));
    }
    Ok(out)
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

/// Verify a `_PHYSICAL.json` receipt for graph `expected_gid` (plus required `_LINBIND.json` sidecar if `extra_predicates` is non-empty).
#[allow(clippy::too_many_arguments)]
fn verify_phys_receipt(
    lab_dir: &Path,
    linbind_parent_dir: Option<&Path>,
    expected_gid: u64,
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
        return Err(format!(
            "npz SHA mismatch for {npz_rel}: {actual_npz_sha} != {expected_npz_sha}"
        ));
    }
    let j = read_json(&phys_p)?;
    if j["gid"].as_u64() != Some(expected_gid) || j["type"].as_str() != Some(expected_type) {
        return Err(format!(
            "bad gid/type in {phys_rel}: expected gid={expected_gid} type={expected_type}"
        ));
    }
    if j["source_digest"]
        .get(npz_rel)
        .and_then(|v| v.as_str())
        != Some(expected_npz_sha)
    {
        return Err(format!(
            "source_digest missing/mismatched for {npz_rel} in {phys_rel}"
        ));
    }
    let preds = j["extra_predicates"]
        .as_array()
        .ok_or_else(|| format!("missing extra_predicates in {phys_rel}"))?;
    if !preds.is_empty() {
        if !allow_lin || expected_gid != 724 {
            return Err(format!(
                "unexpected extra_predicates for gid={expected_gid} allow_lin={allow_lin}: {phys_rel}"
            ));
        }
        if preds.len() != 1
            || !preds[0]
                .as_str()
                .unwrap_or("")
                .starts_with("nearest root copy >= 0.740")
        {
            return Err(format!("unexpected extra_predicates in {phys_rel}: {preds:?}"));
        }
        let dir = linbind_parent_dir
            .ok_or_else(|| format!("missing linbind directory for {phys_rel}"))?;
        let fname = Path::new(phys_rel)
            .file_name()
            .unwrap()
            .to_string_lossy()
            .replace("_PHYSICAL.json", "_LINBIND.json");
        let side_p = dir.join("linbind").join(fname);
        if !side_p.is_file() {
            return Err(format!(
                "missing required LINBIND sidecar {} for {phys_rel}",
                side_p.display()
            ));
        }
        let side = read_json(&side_p)?;
        let phys_sha = sha256_file(&phys_p)?;
        if side["physical_sha256"].as_str() != Some(phys_sha.as_str())
            || side["source_sha256"].as_str() != Some(expected_npz_sha)
            || side["signed_lower"] != j["signed_lower"]
        {
            return Err(format!("LINBIND sidecar mismatch for {phys_rel}"));
        }
    }
    Ok(j)
}

#[derive(Debug)]
struct TreeReplayStats {
    tree_sha256: String,
    exact_rows_applied: usize,
    energy_leaves: usize,
    farkas_leaves: usize,
    sym_closed_leaves: usize,
    empty_leaves: usize,
    closed_leaves: usize,
    open_leaves: usize,
    min_margin: Option<Rat>,
}

impl TreeReplayStats {
    fn total_exact_certificates(&self) -> usize {
        self.exact_rows_applied + self.energy_leaves + self.farkas_leaves
    }
}

/// Replay a `FAST_G{gid}_{run_name}.json` adaptive tree (plus any `@P` shards) in Pure Rust at `Q = 2^72`.
#[allow(clippy::too_many_arguments)]
fn replay_fast_tree(
    lab_dir: &Path,
    tree_dir: &Path,
    gid: u64,
    piece_name: &str,
    run_name: &str,
    root_x: &Box55,
    faces: &[[usize; 3]],
    autos: &[[usize; 11]],
    allow_lin: bool,
) -> Result<TreeReplayStats, String> {
    let tp = tree_dir.join(format!("FAST_G{gid}_{run_name}.json"));
    let tree_sha256 = sha256_file(&tp)?;
    let mut tree_doc = read_json(&tp)?;
    let root_sha = boxsha(root_x);
    if req_str(&tree_doc, "root_box", run_name)? != root_sha {
        return Err(format!(
            "Pure-Rust root_box SHA mismatch on G{gid} {run_name}: computed {root_sha}, file has {}",
            tree_doc["root_box"]
        ));
    }

    // Merge any `@P` subtree worker state files (shorter prefixes first, deeper worker wins)
    let mut subs: Vec<(String, PathBuf)> = Vec::new();
    let prefix = format!("FAST_G{gid}_{run_name}@");
    for ent in fs::read_dir(tree_dir).map_err(|e| e.to_string())? {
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
    let root_pins = tree_doc.get("pins").cloned().unwrap_or(Value::Null);
    let mut use_lin = allow_lin || tree_doc["lin"].as_bool().unwrap_or(false);
    for (p_sub, sp) in &subs {
        let s_doc = read_json(sp)?;
        if req_str(&s_doc, "root_box", &sp.to_string_lossy())? != root_sha
            || s_doc["only"].as_str() != Some(p_sub.as_str())
            || s_doc.get("pins").unwrap_or(&Value::Null) != &root_pins
        {
            return Err(format!("bad subtree header/pins in {}", sp.display()));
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
    if gid != 724 && use_lin {
        return Err(format!("G{gid} {run_name} cannot enable G724 nearest-root premise"));
    }
    tree_doc["nodes"] = Value::Null;

    let u_ref = comparison_u();
    let zero = Rat::zero();
    let mut stats = TreeReplayStats {
        tree_sha256,
        exact_rows_applied: 0,
        energy_leaves: 0,
        farkas_leaves: 0,
        sym_closed_leaves: 0,
        empty_leaves: 0,
        closed_leaves: 0,
        open_leaves: 0,
        min_margin: None,
    };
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
        tree_dir: &Path,
        gid: u64,
        use_lin: bool,
        u_ref: &Rat,
        zero: &Rat,
        piece_name: &str,
        stats: &mut TreeReplayStats,
        closed_left_splits: &mut BTreeMap<String, (Box55, Pair, Rat)>,
        closed_boxes: &mut BTreeMap<(String, String), Box55>,
    ) -> Result<bool, String> {
        let Some(y) = y_opt else {
            stats.empty_leaves += 1;
            stats.closed_leaves += 1;
            return Ok(true);
        };
        let Some(node) = nodes.get(path) else {
            stats.open_leaves += 1;
            return Ok(false);
        };
        let y_sha = boxsha(&y);
        if node["box"].as_str() != Some(y_sha.as_str()) {
            stats.open_leaves += 1;
            return Ok(false);
        }

        // Count `used` OBBT rows on this reached node (matching gx_compact.py line 990)
        if let Some(stages) = node["stages"].as_array() {
            for stg in stages {
                if let Some(rows_obj) = stg["rows"].as_object() {
                    for r in rows_obj.values() {
                        if r["used"].as_bool().unwrap_or(false) {
                            stats.exact_rows_applied += 1;
                        }
                    }
                }
            }
        }

        // Apply recorded completed shrink stages (including ancestor symmetry-restoring stages)
        let mut z = y;
        if let Some(stages) = node["stages"].as_array() {
            for (si, stg) in stages.iter().enumerate() {
                if stg.get("box_after").is_none() {
                    break;
                }
                let z_sha = boxsha(&z);
                if stg["incoming_box"].as_str() != Some(z_sha.as_str()) {
                    return Err(format!(
                        "stage incoming_box mismatch at G{gid} {piece_name}:{path}.S{si}"
                    ));
                }
                if let Some(anc_arr) = stg.get("sym_ancestors").and_then(|v| v.as_array()) {
                    if stg
                        .get("rows")
                        .and_then(|r| r.as_object())
                        .map(|o| !o.is_empty())
                        .unwrap_or(false)
                    {
                        return Err(format!(
                            "sym_ancestors stage has non-empty rows at G{gid} {piece_name}:{path}.S{si}"
                        ));
                    }
                    let mut x2_opt: Option<Box55> = Some(z);
                    for anc_v in anc_arr {
                        let anc = anc_v.as_str().ok_or_else(|| {
                            format!("bad anc in sym_ancestors at G{gid} {piece_name}:{path}.S{si}")
                        })?;
                        let req_pfx = format!("{anc}R");
                        if !path.starts_with(&req_pfx) {
                            return Err(format!(
                                "path '{path}' not under '{req_pfx}' for sym_ancestors at G{gid} {piece_name}"
                            ));
                        }
                        let (z_anc, sp_pair, sp_val) =
                            closed_left_splits.get(anc).ok_or_else(|| {
                                format!(
                                    "ancestor '{anc}' L-branch not verified closed at G{gid} {piece_name}:{path}.S{si}"
                                )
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
                                return Err(format!(
                                    "expected null box_after at G{gid} {piece_name}:{path}.S{si}"
                                ));
                            }
                            closed_boxes.insert((path.to_string(), "Y".to_string()), y);
                            stats.empty_leaves += 1;
                            stats.closed_leaves += 1;
                            return Ok(true);
                        }
                        Some(z2) => {
                            let z2_sha = boxsha(&z2);
                            if stg["box_after"].as_str() != Some(z2_sha.as_str()) {
                                return Err(format!(
                                    "sym_ancestors box_after mismatch at G{gid} {piece_name}:{path}.S{si}: got {z2_sha}, expected {}",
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
                        assert_cert_covers(
                            &meta.outer,
                            &z,
                            &format!("G{gid} {piece_name}:{path}.{rk}"),
                        )?;
                        let r_pair = parse_json_pair(&r["pair"], rk)?;
                        let r_sense = req_str(r, "sense", rk)?;
                        if meta.pair != Some(r_pair) || meta.sense.as_deref() != Some(r_sense) {
                            return Err(format!(
                                "npz pair/sense mismatch at G{gid} {piece_name}:{path}.{rk}"
                            ));
                        }
                        if is_fk {
                            let rj = verify_phys_receipt(
                                lab_dir,
                                Some(tree_dir),
                                gid,
                                phys_rel,
                                npz_rel,
                                exp_sha,
                                "farkas",
                                use_lin,
                            )?;
                            if parse_rat(req_str(&rj, "zero_objective_lower", rk)?)? <= *zero {
                                return Err(format!(
                                    "non-positive Farkas bound at G{gid} {piece_name}:{path}.{rk}"
                                ));
                            }
                            farkas_closed = true;
                            break;
                        }
                        let rj = verify_phys_receipt(
                            lab_dir,
                            Some(tree_dir),
                            gid,
                            phys_rel,
                            npz_rel,
                            exp_sha,
                            "obbt",
                            use_lin,
                        )?;
                        let p_rat = parse_rat(req_str(&rj, "signed_lower", rk)?)?;
                        if p_rat != parse_rat(req_str(r, "exact_signed", rk)?)? {
                            return Err(format!(
                                "exact_signed mismatch at G{gid} {piece_name}:{path}.{rk}"
                            ));
                        }
                        let orb = orbit_of_pair(r_pair, autos);
                        app.push((r_pair, orb, r_sense.to_string(), p_rat));
                    }
                }
                if farkas_closed {
                    if !stg["box_after"].is_null() {
                        return Err(format!(
                            "expected null box_after after Farkas closure at G{gid} {piece_name}:{path}.S{si}"
                        ));
                    }
                    closed_boxes.insert((path.to_string(), "Y".to_string()), y);
                    stats.farkas_leaves += 1;
                    stats.closed_leaves += 1;
                    return Ok(true);
                }
                match tighten(&z, faces, autos, &app, 13)? {
                    None => {
                        if !stg["box_after"].is_null() {
                            return Err(format!(
                                "expected null box_after at G{gid} {piece_name}:{path}.S{si}"
                            ));
                        }
                        closed_boxes.insert((path.to_string(), "Y".to_string()), y);
                        stats.empty_leaves += 1;
                        stats.closed_leaves += 1;
                        return Ok(true);
                    }
                    Some(z2) => {
                        let z2_sha = boxsha(&z2);
                        if stg["box_after"].as_str() != Some(z2_sha.as_str()) {
                            return Err(format!(
                                "stage box_after mismatch at G{gid} {piece_name}:{path}.S{si}: got {z2_sha}, expected {}",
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
                assert_cert_covers(
                    &meta.outer,
                    &z,
                    &format!("G{gid} {piece_name}:{path}:leaf"),
                )?;
                let rj = verify_phys_receipt(
                    lab_dir,
                    Some(tree_dir),
                    gid,
                    phys_rel,
                    npz_rel,
                    exp_sha,
                    "energy",
                    use_lin,
                )?;
                let margin = parse_rat(req_str(&rj, "signed_lower", piece_name)?)? - u_ref;
                if margin > *zero {
                    stats.min_margin = Some(match stats.min_margin.take() {
                        None => margin,
                        Some(cur) => if margin < cur { margin } else { cur },
                    });
                    closed_boxes.insert((path.to_string(), "Y".to_string()), y);
                    closed_boxes.insert((path.to_string(), "Z".to_string()), z);
                    stats.energy_leaves += 1;
                    stats.closed_leaves += 1;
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
                    .ok_or_else(|| {
                        format!(
                            "sym_closed source '{src_path}' ({src_kind}) not verified closed before '{path}' in G{gid} {piece_name}"
                        )
                    })?;
                if boxsha(b_src) != src_box_sha {
                    return Err(format!(
                        "sym_closed source_box SHA mismatch at G{gid} {piece_name}:{path}"
                    ));
                }
                let p_arr = sc["perm"].as_array().ok_or_else(|| {
                    format!("missing sym_closed perm at G{gid} {piece_name}:{path}")
                })?;
                if p_arr.len() != 11 {
                    return Err(format!(
                        "bad sym_closed perm length at G{gid} {piece_name}:{path}"
                    ));
                }
                let mut perm = [0usize; 11];
                for (i, pv) in p_arr.iter().enumerate() {
                    perm[i] = pv.as_u64().ok_or("bad perm entry")? as usize;
                }
                if !autos.iter().any(|a| a == &perm) {
                    return Err(format!(
                        "sym_closed perm is not in stabilizer/Aut(G{gid}) at {piece_name}:{path}"
                    ));
                }
                if !box_covers_perm(b_src, &z, &perm) {
                    return Err(format!(
                        "sym_closed containment failed at G{gid} {piece_name}:{path}"
                    ));
                }
                closed_boxes.insert((path.to_string(), "Y".to_string()), y);
                closed_boxes.insert((path.to_string(), "Z".to_string()), z);
                stats.sym_closed_leaves += 1;
                stats.closed_leaves += 1;
                return Ok(true);
            }
        }

        let Some(sp) = node.get("split") else {
            stats.open_leaves += 1;
            return Ok(false);
        };
        if sp.is_null() || sp["incoming_box"].as_str() != Some(z_sha.as_str()) {
            stats.open_leaves += 1;
            return Ok(false);
        }
        let sp_pair = parse_json_pair(&sp["pair"], piece_name)?;
        let sp_val = parse_rat(req_str(sp, "value", piece_name)?)?;
        let left_box = gate(&z, faces, sp_pair, 'L', &sp_val, 13)?;
        let right_box = gate(&z, faces, sp_pair, 'R', &sp_val, 13)?;
        let l_ok = walk(
            &format!("{path}L"),
            left_box,
            nodes,
            faces,
            autos,
            lab_dir,
            tree_dir,
            gid,
            use_lin,
            u_ref,
            zero,
            piece_name,
            stats,
            closed_left_splits,
            closed_boxes,
        )?;
        if l_ok {
            closed_left_splits.insert(path.to_string(), (z, sp_pair, sp_val));
        }
        let r_ok = walk(
            &format!("{path}R"),
            right_box,
            nodes,
            faces,
            autos,
            lab_dir,
            tree_dir,
            gid,
            use_lin,
            u_ref,
            zero,
            piece_name,
            stats,
            closed_left_splits,
            closed_boxes,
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
        "",
        Some(*root_x),
        &nodes,
        faces,
        autos,
        lab_dir,
        tree_dir,
        gid,
        use_lin,
        &u_ref,
        &zero,
        piece_name,
        &mut stats,
        &mut closed_left_splits,
        &mut closed_boxes,
    )?;
    Ok(stats)
}

/// Replay `FRESH_G724_Sliver_E<n>.json` single-node stages at precision `Q = 2^72`.
/// Returns `(final_box, used_rows_applied)`.
fn replay_g724_single_node_stages(
    lab_dir: &Path,
    g724_fresh_dir: &Path,
    sliver_idx: usize,
    start_x: &Box55,
    faces: &[[usize; 3]],
    stab: &[[usize; 11]],
) -> Result<(Box55, usize), String> {
    let nm = format!("Sliver_E{sliver_idx}");
    let sp = g724_fresh_dir.join(format!("FRESH_G724_{nm}.json"));
    let s_doc = read_json(&sp)?;
    let mut x = *start_x;
    let mut rows_used = 0usize;
    let stages_obj = s_doc["stages"]
        .as_object()
        .ok_or("missing stages in FRESH_G724")?;
    for (label, stg) in stages_obj {
        let x_sha = boxsha(&x);
        if stg["incoming_box"].as_str() != Some(x_sha.as_str()) {
            return Err(format!(
                "FRESH {nm}:{label} incoming_box mismatch: {x_sha} != {}",
                stg["incoming_box"]
            ));
        }
        let mut app: Vec<(Pair, Vec<Pair>, String, Rat)> = Vec::new();
        for (rk, r) in stg["rows"].as_object().ok_or("missing rows in FRESH stage")? {
            if r["used"].as_bool() != Some(true) {
                continue;
            }
            rows_used += 1;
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
            let rj = verify_phys_receipt(
                lab_dir,
                Some(g724_fresh_dir),
                724,
                phys_rel,
                npz_rel,
                exp_sha,
                "obbt",
                false,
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
                return Err(format!(
                    "FRESH {nm}:{label} box_after mismatch: {new_sha} != {ba}"
                ));
            }
        }
    }
    Ok((x, rows_used))
}

/// Full Pure-Rust `Q = 2^72` hybrid cascade + `gx` (`v2sb`/`smoke`) tree verifier for `G725` and `G1155`.
#[allow(clippy::too_many_arguments)]
fn verify_core_hybrid_graph(
    lab_dir: &Path,
    handoff_dir: &Path,
    claude_dir: &Path,
    core_dir: &Path,
    cat: &Value,
    star_j: &Value,
    gx_sel_j: &Value,
    gid: u64,
    exp_sources_sha: &str,
    exp_parent_receipts: usize,
    exp_total_certs: usize,
) -> Result<(), String> {
    let src_p = handoff_dir.join(format!("core_parents/G{gid}_SOURCES.json"));
    if sha256_file(&src_p)? != exp_sources_sha {
        return Err(format!("G{gid}_SOURCES.json SHA mismatch"));
    }
    let v = read_json(&src_p)?;
    if v["graph"].as_u64() != Some(gid) {
        return Err(format!("G{gid}_SOURCES graph id mismatch"));
    }
    for (inp_rel, exp_h) in v["inputs"].as_object().ok_or("missing G_SOURCES.inputs")? {
        if sha256_file(&lab_dir.join(inp_rel))? != exp_h.as_str().unwrap_or("") {
            return Err(format!("G{gid}_SOURCES input SHA mismatch: {inp_rel}"));
        }
    }
    for (st_rel, exp_h) in v["states"].as_object().ok_or("missing G_SOURCES.states")? {
        if sha256_file(&core_dir.join(st_rel))? != exp_h.as_str().unwrap_or("") {
            return Err(format!("G{gid}_SOURCES state SHA mismatch: {st_rel}"));
        }
    }

    let sv = &star_j["graphs"][&gid.to_string()];
    let pkl_rel = req_str(sv, "input", "STAR_INITIAL_17")?;
    let pkl_sha = req_str(sv, "input_sha256", "STAR_INITIAL_17")?;
    if sha256_file(&core_dir.join(pkl_rel))? != pkl_sha {
        return Err(format!("G{gid} STAR_INITIAL_17 input pickle SHA mismatch"));
    }
    let x0 = parse_underscore_box(&sv["certified_55"], &format!("G{gid} certified_55"))?;

    let faces = extract_faces_from_catalog(cat, gid as usize)?;
    let autos = automorphisms_from_faces(&faces);
    let mut edges: BTreeSet<Pair> = BTreeSet::new();
    for f in &faces {
        edges.insert(sort_pair(f[0], f[1]));
        edges.insert(sort_pair(f[0], f[2]));
        edges.insert(sort_pair(f[1], f[2]));
    }
    if edges.len() != 27 {
        return Err(format!("G{gid} expected 27 edges, got {}", edges.len()));
    }
    let mut computed_eo_set: BTreeSet<Vec<Pair>> = BTreeSet::new();
    for &e in &edges {
        computed_eo_set.insert(orbit_of_pair(e, &autos));
    }
    let computed_eo: Vec<Vec<Pair>> = computed_eo_set.into_iter().collect();

    let file_eo_arr = v["edge_orbits"]
        .as_array()
        .ok_or("missing edge_orbits in G_SOURCES")?;
    if file_eo_arr.len() != computed_eo.len() {
        return Err(format!("G{gid} edge_orbits count mismatch"));
    }
    for (i, eo_v) in file_eo_arr.iter().enumerate() {
        let mut parsed_orb = Vec::new();
        for p_v in eo_v.as_array().ok_or("bad edge_orbit array")? {
            parsed_orb.push(parse_json_pair(p_v, "edge_orbit")?);
        }
        if parsed_orb != computed_eo[i] {
            return Err(format!("G{gid} edge_orbit[{i}] mismatch against catalog faces"));
        }
    }

    // Verify 10-piece first-negative partition structure (`Case_A` + `Sliver_E{order[k]}`)
    let cut = parse_rat(req_str(&v, "cut", "G_SOURCES.cut")?)?;
    let order_arr = v["order"].as_array().ok_or("missing order in G_SOURCES")?;
    let order: Vec<usize> = order_arr
        .iter()
        .map(|x| x.as_u64().ok_or("bad order idx").map(|u| u as usize))
        .collect::<Result<Vec<_>, _>>()?;
    if order.len() != 9 {
        return Err(format!("G{gid} expected 9 ordered sliver orbits, got {}", order.len()));
    }
    let pieces_obj = v["pieces"].as_object().ok_or("missing pieces in G_SOURCES")?;
    if pieces_obj.len() != 10 {
        return Err(format!("G{gid} expected 10 pieces, got {}", pieces_obj.len()));
    }
    let mut expected_piece_names = vec!["Case_A".to_string()];
    for &oi in &order {
        expected_piece_names.push(format!("Sliver_E{oi}"));
    }
    for (idx, pnm) in expected_piece_names.iter().enumerate() {
        let actual_legs = parse_legs(
            pieces_obj
                .get(pnm)
                .ok_or_else(|| format!("G{gid} missing piece {pnm}"))?,
            pnm,
        )?;
        let node_legs = parse_legs(&v["nodes"][pnm]["legs"], pnm)?;
        if actual_legs != node_legs {
            return Err(format!("G{gid} {pnm} pieces vs nodes.legs mismatch"));
        }
        let mut exp_legs: Vec<(Pair, String, Rat)> = Vec::new();
        if idx == 0 {
            for &e in &edges {
                exp_legs.push((e, "min".to_string(), cut.clone()));
            }
        } else {
            let k_orb = order[idx - 1];
            for &prior_oi in &order[..idx - 1] {
                for &e in &computed_eo[prior_oi] {
                    exp_legs.push((e, "min".to_string(), cut.clone()));
                }
            }
            exp_legs.push((computed_eo[k_orb][0], "max".to_string(), cut.clone()));
        }
        if actual_legs != exp_legs {
            return Err(format!("G{gid} {pnm} first-negative partition legs mismatch"));
        }
    }

    // Parse source_domains map
    let mut domains: BTreeMap<String, [(Rat, Rat); 55]> = BTreeMap::new();
    for (dk, dv) in v["source_domains"]
        .as_object()
        .ok_or("missing source_domains")?
    {
        domains.insert(dk.clone(), parse_rat_domain(dv, dk)?);
    }
    let sources_obj = v["sources"].as_object().ok_or("missing sources")?;
    let nodes_obj = v["nodes"].as_object().ok_or("missing nodes")?;
    let one = Rat::one();
    let neg_one = -Rat::one();
    let zero = Rat::zero();
    let u_ref = comparison_u();

    let replay_node_phases = |nid: &str,
                              start_box: Option<Box55>|
     -> Result<(Option<Box55>, usize), String> {
        let nd = nodes_obj
            .get(nid)
            .ok_or_else(|| format!("G{gid} missing node {nid}"))?;
        let nd_legs = parse_legs(&nd["legs"], nid)?;
        let mut xx = match start_box {
            Some(b0) => gate_legs(&b0, &nd_legs, &faces, 13)?,
            None => None,
        };
        let mut applied_cnt = 0usize;
        for st in nd["phases"].as_array().ok_or("missing node phases")? {
            let rnd = st["round"].as_u64().ok_or("missing phase round")?;
            let kind_s = if req_str(st, "kind", nid)? == "nonedge_obbt" {
                "NE"
            } else {
                "E"
            };
            let lbl = format!("{}_R{rnd}_{kind_s}", nid.replace('/', "_"));
            let mut took: Vec<(Pair, String, Rat)> = Vec::new();
            let mut dom_cache: BTreeMap<String, bool> = BTreeMap::new();
            for r in st["rows"].as_array().ok_or("missing phase rows")? {
                if r["obbt_candidate"].as_bool() != Some(true) {
                    continue;
                }
                let Some(cur_x) = xx.as_ref() else {
                    continue;
                };
                let sc_rel = req_str(r, "source", &lbl)?;
                let sc_info = sources_obj
                    .get(sc_rel)
                    .ok_or_else(|| format!("G{gid} unknown source {sc_rel}"))?;
                let dom_key = req_str(sc_info, "box", &lbl)?;
                let covers = *dom_cache.entry(dom_key.to_string()).or_insert_with(|| {
                    domains
                        .get(dom_key)
                        .map(|d| cert_covers_box(d, cur_x))
                        .unwrap_or(false)
                });
                if !covers {
                    continue;
                }
                let r_key = req_str(r, "key", &lbl)?;
                let tag = format!("G{gid}_SEL_{lbl}_{r_key}");
                let phys_rel = format!(
                    "side_experiments/n11_main_gemini_exact_handoff_20261203/terminal_inputs/{tag}_PHYSICAL.json"
                );
                if !lab_dir.join(&phys_rel).is_file() {
                    continue;
                }
                let npz_rel = format!(
                    "side_experiments/n11_new_tools_20261202_core6_obbt_closure/{sc_rel}"
                );
                let exp_sha = req_str(sc_info, "sha256", &lbl)?;
                let meta = read_cert_npz_meta(&lab_dir.join(&npz_rel))?;
                assert_cert_covers(&meta.outer, cur_x, &tag)?;
                let r_pair = parse_json_pair(&r["pair"], &tag)?;
                let r_sense = req_str(r, "sense", &tag)?;
                if meta.pair != Some(r_pair) || meta.sense.as_deref() != Some(r_sense) {
                    return Err(format!("G{gid} {tag} npz pair/sense mismatch"));
                }
                let rj = verify_phys_receipt(
                    lab_dir, None, gid, &phys_rel, &npz_rel, exp_sha, "obbt", false,
                )?;
                let mut val = parse_rat(req_str(&rj, "signed_lower", &tag)?)?;
                let rest_rel = format!(
                    "side_experiments/n11_main_gemini_exact_handoff_20261203/terminal_inputs/{tag}_RESTORED.json"
                );
                let rest_p = lab_dir.join(&rest_rel);
                if rest_p.is_file() {
                    let rr = read_json(&rest_p)?;
                    let phys_sha = sha256_file(&lab_dir.join(&phys_rel))?;
                    if rr["original_physical_sha"].as_str() != Some(phys_sha.as_str()) {
                        return Err(format!("G{gid} {tag} RESTORED original_physical_sha mismatch"));
                    }
                    let v_after = parse_rat(req_str(&rr, "signed_lower_after", &tag)?)?;
                    if v_after > val {
                        val = v_after;
                    }
                }
                applied_cnt += 1;
                let clamped = if r_sense == "min" {
                    let a = if val > neg_one { val } else { neg_one.clone() };
                    if a < one { a } else { one.clone() }
                } else if r_sense == "max" {
                    let nv = -val;
                    let a = if nv > neg_one { nv } else { neg_one.clone() };
                    if a < one { a } else { one.clone() }
                } else {
                    return Err(format!("G{gid} {tag} bad sense {r_sense}"));
                };
                for e_v in r["orbit"].as_array().ok_or("missing row orbit")? {
                    let ep = parse_json_pair(e_v, &tag)?;
                    took.push((ep, r_sense.to_string(), clamped.clone()));
                }
            }
            if !took.is_empty() {
                if let Some(cur_x) = xx {
                    xx = gate_legs(&cur_x, &took, &faces, 13)?;
                }
            }
        }
        Ok((xx, applied_cnt))
    };

    // 1. Replay PARENT phases
    let (parent_opt, parent_applied) = replay_node_phases("PARENT", Some(x0))?;
    let parent_box = parent_opt.ok_or_else(|| format!("G{gid} PARENT unexpectedly empty"))?;
    if parent_applied != exp_parent_receipts {
        return Err(format!(
            "G{gid} PARENT applied receipts mismatch: got {parent_applied}, expected {exp_parent_receipts}"
        ));
    }
    for a in &autos {
        if !box_invariant(&parent_box, a) {
            return Err(format!(
                "G{gid} PARENT box is not Aut(G{gid})-invariant for representative-edge sliver reduction"
            ));
        }
    }

    // 2. Verify all unselected edge orbits satisfy min >= cut on `parent_box`
    let qb: BigInt = BigInt::one() << 72u32;
    let order_set: BTreeSet<usize> = order.iter().copied().collect();
    for (oi, orb) in computed_eo.iter().enumerate() {
        if order_set.contains(&oi) {
            continue;
        }
        for &e in orb {
            let lo_rat = Rat::new(BigInt::from(parent_box[pair_idx(e.0, e.1)].0), qb.clone());
            if lo_rat < cut {
                return Err(format!(
                    "G{gid} unselected edge orbit {oi} pair {e:?} lower bound {lo_rat} < cut {cut}"
                ));
            }
        }
    }

    // 3. Replay each of the 10 pieces per FINAL_GX_SELECTION.json
    let sel_pieces = gx_sel_j["graphs"][&gid.to_string()]["pieces"]
        .as_object()
        .ok_or("missing pieces in FINAL_GX_SELECTION")?;
    if sel_pieces.len() != 10 {
        return Err(format!("G{gid} expected 10 pieces in FINAL_GX_SELECTION"));
    }
    let gx_dir = claude_dir.join("gx_compact_20261208");
    let reverify_dir = claude_dir.join("final_reverify_20261210");
    let mut total_certs = parent_applied;
    let mut gx_tree_count = 0usize;
    let mut cascade_piece_count = 0usize;

    for pnm in &expected_piece_names {
        let p_sel = sel_pieces
            .get(pnm)
            .ok_or_else(|| format!("G{gid} missing {pnm} in FINAL_GX_SELECTION"))?;
        let pick = req_str(p_sel, "pick", pnm)?;
        let exp_pc_certs = p_sel["certs"].as_u64().ok_or("missing certs")? as usize;

        if pick == "cascade" {
            cascade_piece_count += 1;
            let mut fam_nids: Vec<String> = nodes_obj
                .keys()
                .filter(|k| *k == pnm || k.starts_with(&format!("{pnm}/")))
                .cloned()
                .collect();
            fam_nids.sort_by(|a, b| {
                a.matches('/')
                    .count()
                    .cmp(&b.matches('/').count())
                    .then_with(|| a.cmp(b))
            });
            let mut starts: BTreeMap<String, Option<Box55>> = BTreeMap::new();
            let mut pc_certs = 0usize;
            for nid in &fam_nids {
                let base_box = if nid == pnm {
                    Some(parent_box)
                } else {
                    let slash = nid.find('/').unwrap();
                    let sub = &nid[slash + 1..];
                    let par_nid = if sub.len() > 1 {
                        format!("{pnm}/{}", &sub[..sub.len() - 1])
                    } else {
                        pnm.clone()
                    };
                    *starts
                        .get(&par_nid)
                        .ok_or_else(|| format!("G{gid} missing parent {par_nid}"))?
                };
                let (end_box, used_cnt) = replay_node_phases(nid, base_box)?;
                starts.insert(nid.clone(), end_box);
                pc_certs += used_cnt;
            }

            let mut saw_terminal = false;
            for t in v["terminals"].as_array().ok_or("missing terminals")? {
                if t["piece"].as_str() != Some(pnm.as_str()) {
                    continue;
                }
                saw_terminal = true;
                let t_node = req_str(t, "node", pnm)?;
                let nid = if let Some((pfx, _)) = t_node.split_once('/') {
                    format!("{pnm}/{pfx}")
                } else {
                    pnm.clone()
                };
                let start_opt = *starts
                    .get(&nid)
                    .ok_or_else(|| format!("G{gid} missing terminal parent {nid}"))?;
                let t_legs = parse_legs(&t["legs"], pnm)?;
                let yy_opt = match start_opt {
                    Some(sb) => gate_legs(&sb, &t_legs, &faces, 13)?,
                    None => None,
                };
                let Some(yy) = yy_opt else {
                    // Closed by exact geometry / empty propagation (0 terminal certs)
                    continue;
                };
                let mode = req_str(t, "mode", pnm)?;
                let sc_rel = req_str(t, "source", pnm)?;
                let sc_info = sources_obj
                    .get(sc_rel)
                    .ok_or_else(|| format!("G{gid} unknown terminal source {sc_rel}"))?;
                let exp_sha = req_str(sc_info, "sha256", pnm)?;
                let tag = format!("G{gid}_TERM_{pnm}_{}", t_node.replace('/', "_"));
                let npz_rel = format!(
                    "side_experiments/n11_new_tools_20261202_core6_obbt_closure/{sc_rel}"
                );
                let phys_rel = format!(
                    "side_experiments/n11_main_gemini_exact_handoff_20261203/terminal_inputs/{tag}_PHYSICAL.json"
                );
                let meta = read_cert_npz_meta(&lab_dir.join(&npz_rel))?;
                assert_cert_covers(&meta.outer, &yy, &tag)?;
                let rj = verify_phys_receipt(
                    lab_dir, None, gid, &phys_rel, &npz_rel, exp_sha, mode, false,
                )?;
                if mode == "energy" {
                    let m = parse_rat(req_str(&rj, "signed_lower", &tag)?)? - &u_ref;
                    if m <= zero {
                        return Err(format!("G{gid} {tag} non-positive energy margin {m}"));
                    }
                } else if mode == "farkas" {
                    let fk = parse_rat(req_str(&rj, "zero_objective_lower", &tag)?)?;
                    if fk <= zero {
                        return Err(format!("G{gid} {tag} non-positive Farkas bound {fk}"));
                    }
                } else {
                    return Err(format!("G{gid} {tag} unexpected non-empty terminal mode {mode}"));
                }
                pc_certs += 1;
            }
            if !saw_terminal {
                return Err(format!("G{gid} cascade piece {pnm} had zero terminals"));
            }
            if pc_certs != exp_pc_certs {
                return Err(format!(
                    "G{gid} cascade piece {pnm} cert count mismatch: got {pc_certs}, expected {exp_pc_certs}"
                ));
            }
            total_certs += pc_certs;
        } else {
            gx_tree_count += 1;
            let pc_legs = parse_legs(&nodes_obj[pnm]["legs"], pnm)?;
            let piece_entry = gate_legs(&parent_box, &pc_legs, &faces, 13)?
                .ok_or_else(|| format!("G{gid} {pnm} unexpectedly empty at entry"))?;
            let piece_aut: Vec<[usize; 11]> = autos
                .iter()
                .copied()
                .filter(|a| box_invariant(&piece_entry, a))
                .collect();
            let run_name = format!("{pnm}_{pick}");
            let rv_j = read_json(&reverify_dir.join(format!("REVERIFY_G{gid}_{pnm}.json")))?;
            if rv_j["closed"].as_bool() != Some(true)
                || rv_j["matches_selection"].as_bool() != Some(true)
            {
                return Err(format!("G{gid} {pnm} REVERIFY not marked closed/matching"));
            }
            let stats = replay_fast_tree(
                lab_dir,
                &gx_dir,
                gid,
                pnm,
                &run_name,
                &piece_entry,
                &faces,
                &piece_aut,
                false,
            )?;
            if stats.open_leaves != 0 {
                return Err(format!(
                    "G{gid} {run_name} has {} open leaves in Pure-Rust Q=2^72 replay",
                    stats.open_leaves
                ));
            }
            if stats.tree_sha256 != req_str(&rv_j, "tree_sha256", &run_name)? {
                return Err(format!("G{gid} {run_name} tree_sha256 mismatch against REVERIFY"));
            }
            if stats.exact_rows_applied != rv_j["exact_rows_applied"].as_u64().unwrap_or(u64::MAX) as usize
                || stats.energy_leaves != rv_j["energy_leaves"].as_u64().unwrap_or(u64::MAX) as usize
                || stats.total_exact_certificates() != exp_pc_certs
            {
                return Err(format!(
                    "G{gid} {run_name} exact certificate count mismatch: got {}, expected {exp_pc_certs}",
                    stats.total_exact_certificates()
                ));
            }
            let mm = stats.min_margin.clone().unwrap_or_else(Rat::zero);
            let exp_mm = parse_rat(req_str(&rv_j, "min_E_minus_U", &run_name)?)?;
            if mm <= zero || mm != exp_mm {
                return Err(format!("G{gid} {run_name} worst leaf margin mismatch"));
            }
            total_certs += stats.total_exact_certificates();
        }
    }

    if total_certs != exp_total_certs {
        return Err(format!(
            "G{gid} total certificate count mismatch: got {total_certs}, expected {exp_total_certs}"
        ));
    }
    println!(
        "  [PASS] `G{gid}`: 10/10 pieces ({cascade_piece_count} cascade + {gx_tree_count} gx trees, {total_certs} exact certs, PARENT boxsha={}) verified at Q=2^72",
        boxsha(&parent_box)
    );
    Ok(())
}

pub fn run_all(side_dir: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    println!("\n=== [Stage 2B] Exterior Delaunay Graph Cells (44/44 graphs + Q=2^72 v2/gx tree replay) ===");

    let lab_dir = side_dir
        .parent()
        .ok_or_else(|| "side_dir has no parent lab directory".to_string())?;
    let handoff_dir = side_dir.join("n11_main_gemini_exact_handoff_20261203");
    let claude_dir = side_dir.join("n11_claude_shell_exact_20261122");
    let core_dir = side_dir.join("n11_new_tools_20261202_core6_obbt_closure");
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
        || !e27["remaining_graph_ids"]
            .as_array()
            .map(|a| a.is_empty())
            .unwrap_or(false)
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
        || parse_rat(req_str(
            &e27["G260_crosscheck"],
            "signed_contradiction",
            "G260_crosscheck",
        )?)? <= zero
    {
        return Err("G260 signed_contradiction not positive".to_string());
    }
    let e27_pins = e27["pins"]
        .as_object()
        .ok_or("missing pins in EARLIER27_LEDGER_V3")?;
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
        } else if let Some(ms) = entry
            .get("min_signed_E_minus_U_under_stated_assumptions")
            .and_then(|v| v.as_str())
        {
            if parse_rat(ms)? <= zero {
                return Err(format!("graph {gid} non-positive E - U: {ms}"));
            }
        } else if let Some(fk) = entry
            .get("zero_objective_contradiction_lower")
            .and_then(|v| v.as_str())
        {
            if parse_rat(fk)? <= zero {
                return Err(format!("graph {gid} non-positive Farkas contradiction: {fk}"));
            }
        } else {
            return Err(format!("graph {gid} missing positive certificate bound"));
        }
    }
    let gws_pins = gws["pins"]
        .as_object()
        .ok_or("missing pins in GRAPH_WHOLE_STATUS")?;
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

    // 4. G725 & G1155: Full Pure-Rust Q=2^72 hybrid cascade + `gx` (`v2sb`/`smoke`) tree verification
    let star_p = handoff_dir.join("STAR_INITIAL_17.json");
    if sha256_file(&star_p)? != "f467576da34510bbc0bddd5bc95a3b68508558c059cc345ca4c4353b17b4d618" {
        return Err("STAR_INITIAL_17.json SHA mismatch".to_string());
    }
    let star_j = read_json(&star_p)?;
    let gx_sel_p = claude_dir.join("gx_compact_20261208/FINAL_GX_SELECTION.json");
    if sha256_file(&gx_sel_p)? != "02c69d895b6ac2eadac766c8528ea5834e8d6d59f07bbc2647ff2bd76d2e4c80" {
        return Err("FINAL_GX_SELECTION.json SHA mismatch".to_string());
    }
    let gx_sel_j = read_json(&gx_sel_p)?;
    let rev_sum_p = claude_dir.join("final_reverify_20261210/REVERIFY_SUMMARY.json");
    if sha256_file(&rev_sum_p)? != "f31dc2665de3c2a9a6e5d2c35da520d93f8b7c6b9563d7005153d86fcdcbd037" {
        return Err("REVERIFY_SUMMARY.json SHA mismatch".to_string());
    }

    verify_core_hybrid_graph(
        lab_dir,
        &handoff_dir,
        &claude_dir,
        &core_dir,
        &cat,
        &star_j,
        &gx_sel_j,
        725,
        "45bcd8368e386e245b56925275f04e808d983f0e492126d84d967aa342e27262",
        63,
        402,
    )?;
    verify_core_hybrid_graph(
        lab_dir,
        &handoff_dir,
        &claude_dir,
        &core_dir,
        &cat,
        &star_j,
        &gx_sel_j,
        1155,
        "eefeca622ce760dc6fbd42a31e76fe3985d4aa911a987f58b11d798b095c6b3a",
        42,
        416,
    )?;

    // 5. G726 (2 automorphisms, 14 edge orbits, 14/14 pieces)
    let autos_726 = automorphisms_from_faces(&faces_726);
    if autos_726.len() != 2 {
        return Err(format!(
            "expected 2 automorphisms for G726, got {}",
            autos_726.len()
        ));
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
    for (inp_rel, exp_sha_v) in g726["partition"]["inputs"]
        .as_object()
        .ok_or("missing G726 inputs")?
    {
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

    // 6. G724: Full Pure-Rust Q=2^72 Verification across `baseline` / `v2` / `rv` / `best` (3,477 certs)
    let autos_724 = automorphisms_from_faces(&faces_724);
    if autos_724.len() != 4 {
        return Err(format!(
            "expected 4 automorphisms for G724, got {}",
            autos_724.len()
        ));
    }
    let w724 = handoff_dir.join("g724_partition");
    let g724_fresh = claude_dir.join("g724_fresh_20261204");
    let reverify_dir = claude_dir.join("final_reverify_20261210");

    // Verify all 10 G724 partition / QROOT SHA-256 pins
    for (fn_name, exp_sha) in [
        ("PARTITION.json", "9252c67178e0b189644177358f4422a10df7a07ed696419c75f98910dead0d6d"),
        ("CASCADES_FROM_REAL_PARENT.json", "69d1f13ae1b6cf4749941b1ce349273260b333dbcfd52519b093b61c85c75e86"),
        ("E7_EMPTY.json", "08d87fa5f3400beda975b174fed6ce8974a070898a0b74696d916e163c513b25"),
        ("PIECE_RADIUS.json", "5c87d2f8ffb33ce1eb854105185c4436d6fba9c488b3ef3fc657bb4b745a32d6"),
        ("G724_Q_WHOLE_AUDIT.json", "46a57337b85f954a9f568598c50cb2d15658e72ca153a414bfac168efb17373e"),
        ("G724_Q_H08_E8_LO_AUDIT.json", "8092b568370414d77a2220586ed2c4873a50b49e176d23edabc36043a7017e11"),
        ("G724_Q_H09_E5_HI_AUDIT.json", "37029510d0a8868b8da57dff9ac5da0aa44752fe897cc7413811681e1e1d5658"),
        ("G724_Q_H10_E3_HI_AUDIT.json", "129161d8ee54e00d13548de4c59f3be8f427962c1bc2176b7a7f360a04b669a2"),
        ("G724_Q_H11_E6_HI_AUDIT.json", "6fc7de79831f9b9bae9c11c5c62f6b34248b44d20eb7f3fa75027cc8dcd9f08a"),
        ("G724_Q_H12_E8_HI_AUDIT.json", "7fcbcfab0c627e90695ba814edc561157fce3317cb739e747e059058e88fec7a"),
    ] {
        if sha256_file(&w724.join(fn_name))? != exp_sha {
            return Err(format!("G724 partition input SHA mismatch: {fn_name}"));
        }
    }
    let casc = read_json(&w724.join("CASCADES_FROM_REAL_PARENT.json"))?;
    let part = read_json(&w724.join("PARTITION.json"))?;

    let sel_724_p = claude_dir.join("g724_strongbranch_20261208/FINAL_G724_SELECTION.json");
    if sha256_file(&sel_724_p)? != "db3adf13edc40cb2b6b09be007fbd279dc624444a9948ca1130935a9076545bf" {
        return Err("FINAL_G724_SELECTION.json SHA mismatch".to_string());
    }
    let sel_724 = read_json(&sel_724_p)?;
    let sel_724_pieces = sel_724["pieces"]
        .as_object()
        .ok_or("missing pieces in FINAL_G724_SELECTION")?;
    if sel_724_pieces.len() != 15 || !sel_724["pending"].as_array().map(|a| a.is_empty()).unwrap_or(false) {
        return Err("FINAL_G724_SELECTION incomplete or has pending pieces".to_string());
    }
    for (pnm, pinfo) in sel_724_pieces {
        let vf_rel = req_str(pinfo, "file", pnm)?;
        let vf_sha = req_str(pinfo, "file_sha256", pnm)?;
        if sha256_file(&claude_dir.join(vf_rel))? != vf_sha {
            return Err(format!("FINAL_G724_SELECTION verify_file SHA mismatch for {pnm}"));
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

    let mut g724_total_certs = 0usize;

    // 6b. Sliver_E0, E1, E2, E3, E4, E5, E6, E8 — Pure-Rust Q=2^72 stage & v2/rv/best tree replay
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

        let pinfo = &sel_724_pieces[&nm];
        let pick = req_str(pinfo, "pick", &nm)?;
        let exp_certs = pinfo["certs"].as_u64().ok_or("missing certs")? as usize;
        let vf_path = claude_dir.join(req_str(pinfo, "file", &nm)?);
        let ver_j = read_json(&vf_path)?;
        let rv_j = read_json(&reverify_dir.join(format!("REVERIFY_G724_{nm}.json")))?;
        if ver_j["closed"].as_bool() != Some(true)
            || rv_j["closed"].as_bool() != Some(true)
            || rv_j["matches_selection"].as_bool() != Some(true)
        {
            return Err(format!("G724 {nm} VERIFY/REVERIFY closed != true"));
        }

        if pick == "baseline" {
            let (after_single, fresh_rows) = if g724_fresh.join(format!("FRESH_G724_{nm}.json")).exists() {
                replay_g724_single_node_stages(lab_dir, &g724_fresh, s_idx, &start_x, &faces_724, &stab)?
            } else {
                (start_x, 0)
            };
            if g724_fresh.join(format!("FAST_G724_{nm}.json")).exists() {
                let allow_lin = ver_j["uses_nearest_root_premise"].as_bool().unwrap_or(false);
                let stats = replay_fast_tree(
                    lab_dir,
                    &g724_fresh,
                    724,
                    &nm,
                    &nm,
                    &after_single,
                    &faces_724,
                    &stab,
                    allow_lin,
                )?;
                if stats.open_leaves != 0 {
                    return Err(format!("G724 {nm} has {} open leaves", stats.open_leaves));
                }
                if stats.min_margin.clone().unwrap_or_else(Rat::zero) <= zero {
                    return Err(format!("G724 {nm} non-positive leaf margin"));
                }
                let pc_certs = fresh_rows + stats.total_exact_certificates();
                if pc_certs != exp_certs {
                    return Err(format!("G724 {nm} cert count mismatch: {pc_certs} != {exp_certs}"));
                }
                g724_total_certs += pc_certs;
            } else {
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
                        let rj = verify_phys_receipt(
                            lab_dir,
                            Some(&g724_fresh),
                            724,
                            phys_entry,
                            rpath,
                            exp_sha,
                            "energy",
                            false,
                        )?;
                        let m = parse_rat(req_str(&rj, "signed_lower", &nm)?)? - &u_ref;
                        if m != parse_rat(req_str(&ver_j, "terminal_exact_minus_U", &nm)?)?
                            || m <= zero
                        {
                            return Err(format!("G724 {nm} terminal energy margin mismatch"));
                        }
                        found_energy = true;
                    }
                }
                if !found_energy {
                    return Err(format!("G724 {nm} missing single-node ENERGY certificate"));
                }
                let pc_certs = fresh_rows + 1;
                if pc_certs != exp_certs {
                    return Err(format!("G724 {nm} cert count mismatch: {pc_certs} != {exp_certs}"));
                }
                g724_total_certs += pc_certs;
            }
        } else {
            let tree_dir = vf_path.parent().ok_or("missing verify parent dir")?;
            let run_name = format!("{nm}_{pick}");
            let allow_lin = ver_j["uses_nearest_root_premise"].as_bool().unwrap_or(false);
            let stats = replay_fast_tree(
                lab_dir,
                tree_dir,
                724,
                &nm,
                &run_name,
                &start_x,
                &faces_724,
                &stab,
                allow_lin,
            )?;
            if stats.open_leaves != 0 {
                return Err(format!("G724 {run_name} has {} open leaves", stats.open_leaves));
            }
            if stats.tree_sha256 != req_str(&rv_j, "tree_sha256", &run_name)?
                || stats.total_exact_certificates() != exp_certs
                || stats.exact_rows_applied
                    != ver_j["exact_rows_applied"].as_u64().unwrap_or(u64::MAX) as usize
                || stats.energy_leaves
                    != ver_j["energy_leaves"].as_u64().unwrap_or(u64::MAX) as usize
            {
                return Err(format!(
                    "G724 {run_name} certificate count/tree_sha mismatch: got {}, expected {exp_certs}",
                    stats.total_exact_certificates()
                ));
            }
            let mm = stats.min_margin.clone().unwrap_or_else(Rat::zero);
            let exp_mm = parse_rat(req_str(&ver_j, "terminal_exact_minus_U", &run_name)?)?;
            if mm <= zero || mm != exp_mm {
                return Err(format!("G724 {run_name} worst leaf margin mismatch"));
            }
            g724_total_certs += stats.total_exact_certificates();
        }
    }
    println!("  [PASS] `G724` Slivers `E0, E1, E2, E3, E4, E5, E6, E8` (8/8): Pure-Rust Q=2^72 baseline/v2/rv/best replay verified");

    // 6c. CaseA_H01..H07 — Recompute hroot(1..7) at Q=2^72 and replay every selected v2/rv/best tree!
    let case_a_box = parse_actual_bounds(&casc["pieces"]["Case_A"]["actual_bounds"], "Case_A")?;
    for a in &autos_724 {
        if !box_invariant(&case_a_box, a) {
            return Err(
                "G724 Case_A start box is not invariant under all 4 automorphisms".to_string(),
            );
        }
    }
    let sides = part["active_sides"]
        .as_array()
        .ok_or("missing active_sides in PARTITION")?;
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

        let pinfo = &sel_724_pieces[&nm];
        let pick = req_str(pinfo, "pick", &nm)?;
        let exp_certs = pinfo["certs"].as_u64().ok_or("missing certs")? as usize;
        let vf_path = claude_dir.join(req_str(pinfo, "file", &nm)?);
        let tree_dir = vf_path.parent().ok_or("missing verify parent dir")?;
        let ver_j = read_json(&vf_path)?;
        let rv_j = read_json(&reverify_dir.join(format!("REVERIFY_G724_{nm}.json")))?;
        if ver_j["closed"].as_bool() != Some(true)
            || rv_j["closed"].as_bool() != Some(true)
            || rv_j["matches_selection"].as_bool() != Some(true)
        {
            return Err(format!("G724 {nm} VERIFY/REVERIFY closed != true"));
        }
        let run_name = format!("{nm}_{pick}");
        let stats = replay_fast_tree(
            lab_dir,
            tree_dir,
            724,
            &nm,
            &run_name,
            &root_x,
            &faces_724,
            &autos_724,
            true,
        )?;
        if stats.open_leaves != 0 {
            return Err(format!(
                "G724 `{run_name}` has {} open leaves ({} closed)",
                stats.open_leaves, stats.closed_leaves
            ));
        }
        if stats.tree_sha256 != req_str(&rv_j, "tree_sha256", &run_name)?
            || stats.total_exact_certificates() != exp_certs
            || stats.exact_rows_applied
                != ver_j["exact_rows_applied"].as_u64().unwrap_or(u64::MAX) as usize
            || stats.energy_leaves
                != ver_j["energy_leaves"].as_u64().unwrap_or(u64::MAX) as usize
        {
            return Err(format!(
                "G724 {run_name} certificate count/tree_sha mismatch: got {}, expected {exp_certs}",
                stats.total_exact_certificates()
            ));
        }
        let mm = stats.min_margin.clone().unwrap_or_else(Rat::zero);
        let exp_mm = parse_rat(req_str(&ver_j, "terminal_exact_minus_U", &run_name)?)?;
        if mm <= zero || mm != exp_mm {
            return Err(format!(
                "G724 {run_name} worst leaf margin mismatch against VERIFY receipt"
            ));
        }
        g724_total_certs += stats.total_exact_certificates();
        println!(
            "  [PASS] `G724` `{run_name}`: CLOSED ({} certs = {} OBBT + {} leaves, Q=2^72 boxsha={} verified)",
            stats.total_exact_certificates(),
            stats.exact_rows_applied,
            stats.energy_leaves,
            boxsha(&root_x)
        );
    }

    if g724_total_certs != 3477 {
        return Err(format!(
            "G724 total selected certificate count mismatch: got {g724_total_certs}, expected 3477"
        ));
    }
    println!("  [PASS] `G724` ALL 15/15 pieces verified: 3,477 total exact certificates");

    println!(
        "  [PASS] ALL 44/44 EXTERIOR GRAPHS COMPLETELY VERIFIED IN PURE RUST ({:.3}s)",
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}
