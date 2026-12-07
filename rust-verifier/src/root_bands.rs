//! Stage 2 pure-Rust verifier for all 8 `Root 0.0001..0.74` shell bands,
//! including sub-annulus chart guard padding, SHA-256 provenance pins,
//! `JOINT_BUDGET_V4.json`, and the exact 8,192-slot partition of the last band exterior.

use crate::rational::{parse_rat, sha256_file, Rat};
use num_traits::Zero;
use serde_json::Value;
use std::fs;
use std::path::Path;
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

fn parse_slot(slot: &str) -> Result<usize, String> {
    let (id_s, half_s) = slot
        .split_once(':')
        .ok_or_else(|| format!("bad half-cell slot '{slot}'"))?;
    let id: usize = id_s
        .parse()
        .map_err(|e| format!("bad cell id in '{slot}': {e}"))?;
    if id >= 4096 {
        return Err(format!("cell id out of 0..4096 in '{slot}'"));
    }
    let h = match half_s {
        "left" => 0usize,
        "right" => 1usize,
        _ => return Err(format!("bad half side in '{slot}'")),
    };
    Ok(2 * id + h)
}

pub fn run_all(side_dir: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    println!("\n=== [Stage 2A] Root 0.0001..0.74 Shell Bands (8/8 bands + 8,192 exterior half-cells) ===");

    let lab_dir = side_dir
        .parent()
        .ok_or_else(|| "side_dir has no parent lab directory".to_string())?;
    let u_ref = comparison_u();
    let zero = Rat::zero();
    let pad_7e12 = parse_rat("7/1000000000000")?;

    // 0. Exact rational seam continuity across all 8 Lean RootShellCover bands
    let seams: [(&str, &str, &str); 8] = [
        ("early", "1/10000", "11/50"),
        ("noLocalizer", "11/50", "16/50"),
        ("nearestCopy", "16/50", "21/50"),
        ("annuli", "21/50", "9/20"),
        ("registered", "45/100", "69/100"),
        ("november", "69/100", "14630727/20000000"),
        ("bridge", "14630727/20000000", "1170599/1600000"),
        ("last", "1170599/1600000", "37/50"),
    ];
    let mut cursor = parse_rat("1/10000")?;
    for (name, lo_s, hi_s) in &seams {
        let lo = parse_rat(lo_s)?;
        let hi = parse_rat(hi_s)?;
        if lo != cursor {
            return Err(format!("root band seam gap before {name}: {lo} != {cursor}"));
        }
        if lo >= hi {
            return Err(format!("empty/reversed root band {name}: {lo} >= {hi}"));
        }
        cursor = hi;
    }
    if cursor != parse_rat("37/50")? {
        return Err(format!("root bands end at {cursor}, expected 37/50"));
    }

    // 1. Band 1: early [1/10000, 11/50]
    let early_p = side_dir.join("n11_main_root074_ancestors_exact_20261203/early_root/EARLY_ROOT.json");
    let early = read_json(&early_p)?;
    if parse_rat(req_str(&early, "U", "EARLY_ROOT")?)? != u_ref {
        return Err("EARLY_ROOT U mismatch".to_string());
    }
    if early["center"]["policy_row"].as_i64() != Some(227) {
        return Err("EARLY_ROOT policy_row != 227".to_string());
    }
    let early_margin = parse_rat(req_str(&early["bounds"], "normalized_small", "EARLY_ROOT.bounds")?)?;
    if early_margin < parse_rat("1/100000000000")? {
        return Err(format!("EARLY_ROOT normalized_small too small: {early_margin}"));
    }
    if let Some(arr) = early["inputs"].as_array() {
        for inp in arr {
            let p_rel = req_str(inp, "path", "EARLY_ROOT.inputs")?;
            let exp_sha = req_str(inp, "sha256", "EARLY_ROOT.inputs")?;
            let fp = lab_dir.join(p_rel);
            if fp.exists() && sha256_file(&fp)? != exp_sha {
                return Err(format!("EARLY_ROOT input SHA mismatch: {p_rel}"));
            }
        }
    }
    println!("  [PASS] Band 1 `early` [0.0001, 0.22]: E - U >= 10^-11 verified");

    // 2. Band 2: noLocalizer [11/50, 16/50] (5 sub-annuli)
    let frame_sha = sha256_file(&side_dir.join("n11_main_shell070_registration_20261125/registration/FRAME.json"))?;
    let metric_sha = sha256_file(&side_dir.join("n11_main_exact_shell072_20261125/assembly/METRIC.json"))?;
    for &(a, b) in &[(22i64, 24i64), (24, 26), (26, 28), (28, 30), (30, 32)] {
        let p = side_dir.join(format!("n11_claude_shell_exact_20261122/root_low_20261204/work/pure_{a}_{b}/EXACT_96.json"));
        let j = read_json(&p)?;
        if j["closed"].as_bool() != Some(true) {
            return Err(format!("pure_{a}_{b} not closed"));
        }
        let m = parse_rat(req_str(&j, "ordinary_E_minus_U", "pure EXACT_96")?)?;
        if m <= zero {
            return Err(format!("pure_{a}_{b} non-positive margin: {m}"));
        }
        let iv = j["interval"].as_array().ok_or("missing interval in pure EXACT_96")?;
        let lo = parse_rat(iv[0].as_str().ok_or("bad lo")?)?;
        let hi = parse_rat(iv[1].as_str().ok_or("bad hi")?)?;
        let req_lo = parse_rat(&format!("{a}/100"))? - &pad_7e12;
        let req_hi = parse_rat(&format!("{b}/100"))? + &pad_7e12;
        if lo > req_lo || hi < req_hi {
            return Err(format!("pure_{a}_{b} insufficient chart pad: [{lo}, {hi}]"));
        }
        let pins = j["pins"].as_object().ok_or("missing pins in pure EXACT_96")?;
        if pins.get("side_experiments/n11_main_shell070_registration_20261125/registration/FRAME.json").and_then(|v| v.as_str()) != Some(frame_sha.as_str())
            || pins.get("side_experiments/n11_main_exact_shell072_20261125/assembly/METRIC.json").and_then(|v| v.as_str()) != Some(metric_sha.as_str())
        {
            return Err(format!("pure_{a}_{b} FRAME/METRIC pin mismatch"));
        }
        for rk in ["0", "1", "2", "3", "4"] {
            let norm = parse_rat(req_str(&j["rows"][rk], "normalized", "pure row")?)?;
            if norm <= zero {
                return Err(format!("pure_{a}_{b} row {rk} non-positive: {norm}"));
            }
        }
    }
    println!("  [PASS] Band 2 `noLocalizer` [0.22, 0.32]: 5/5 sub-annuli & FRAME/METRIC pins verified");

    // 3. Band 3: nearestCopy [16/50, 21/50] (5 sub-annuli)
    for &(a, b) in &[(32i64, 34i64), (34, 36), (36, 38), (38, 40), (40, 42)] {
        let dir = side_dir.join(format!("n11_main_gemini_exact_handoff_20261203/root_late/work/tight_{a}_{b}"));
        let mut exact_file = None;
        for ent in fs::read_dir(&dir).map_err(|e| format!("readdir {}: {e}", dir.display()))? {
            let ent = ent.map_err(|e| e.to_string())?;
            let nm = ent.file_name().to_string_lossy().to_string();
            if nm.starts_with("EXACT_") && nm.ends_with(".json") {
                exact_file = Some(ent.path());
                break;
            }
        }
        let p = exact_file.ok_or_else(|| format!("missing EXACT_*.json in {}", dir.display()))?;
        let j = read_json(&p)?;
        if j["closed"].as_bool() != Some(true) {
            return Err(format!("tight_{a}_{b} not closed"));
        }
        let m = parse_rat(req_str(&j, "ordinary_E_minus_U", "tight EXACT")?)?;
        if m <= zero {
            return Err(format!("tight_{a}_{b} non-positive margin: {m}"));
        }
        let iv = j["interval"].as_array().ok_or("missing interval in tight EXACT")?;
        let lo = parse_rat(iv[0].as_str().ok_or("bad lo")?)?;
        let hi = parse_rat(iv[1].as_str().ok_or("bad hi")?)?;
        let req_lo = parse_rat(&format!("{a}/100"))? - &pad_7e12;
        let req_hi = parse_rat(&format!("{b}/100"))? + &pad_7e12;
        if lo > req_lo || hi < req_hi {
            return Err(format!("tight_{a}_{b} insufficient chart pad: [{lo}, {hi}]"));
        }
        let pins = j["pins"].as_object().ok_or("missing pins in tight EXACT")?;
        if pins.get("side_experiments/n11_main_shell070_registration_20261125/registration/FRAME.json").and_then(|v| v.as_str()) != Some(frame_sha.as_str())
            || pins.get("side_experiments/n11_main_exact_shell072_20261125/assembly/METRIC.json").and_then(|v| v.as_str()) != Some(metric_sha.as_str())
        {
            return Err(format!("tight_{a}_{b} FRAME/METRIC pin mismatch"));
        }
    }
    println!("  [PASS] Band 3 `nearestCopy` [0.32, 0.42]: 5/5 sub-annuli & FRAME/METRIC pins verified");

    // 4. Band 4: annuli [21/50, 9/20] (3 sub-annuli: 43, 44, 45)
    let ann_p = side_dir.join("n11_main_gemini_exact_handoff_20261203/root_late/VERIFIED_ANNULI.json");
    let ann = read_json(&ann_p)?;
    let acc = ann["accepted"].as_array().ok_or("missing accepted in VERIFIED_ANNULI")?;
    if acc.len() != 3 {
        return Err(format!("expected 3 accepted annuli, got {}", acc.len()));
    }
    let mut ann_cur = parse_rat("21/50")?;
    for item in acc {
        let piv = item["physical_interval"].as_array().ok_or("missing physical_interval")?;
        let plo = parse_rat(piv[0].as_str().ok_or("bad plo")?)?;
        let phi = parse_rat(piv[1].as_str().ok_or("bad phi")?)?;
        if plo != ann_cur {
            return Err(format!("annuli seam mismatch: {plo} != {ann_cur}"));
        }
        ann_cur = phi.clone();
        let cg = item["chart_guard"].as_array().ok_or("missing chart_guard")?;
        let clo = parse_rat(cg[0].as_str().ok_or("bad clo")?)?;
        let chi = parse_rat(cg[1].as_str().ok_or("bad chi")?)?;
        if clo > &plo - &pad_7e12 || chi < &phi + &pad_7e12 {
            return Err("annuli chart_guard insufficient".to_string());
        }
        if parse_rat(req_str(item, "ordinary_E_minus_U", "annuli")?)? <= zero {
            return Err("annuli non-positive ordinary_E_minus_U".to_string());
        }
        for (rp, rsha) in item["receipts"].as_object().ok_or("missing annuli receipts")? {
            let fp = lab_dir.join(rp);
            if sha256_file(&fp)? != rsha.as_str().unwrap_or("") {
                return Err(format!("annuli receipt SHA mismatch: {rp}"));
            }
        }
    }
    if ann_cur != parse_rat("9/20")? {
        return Err(format!("annuli end at {ann_cur}, expected 9/20"));
    }
    println!("  [PASS] Band 4 `annuli` [0.42, 0.45]: 3/3 sub-annuli & sub-receipt SHAs verified");

    // 5. Band 5: registered [45/100, 69/100] (24 shells: 46..=69)
    let reg_p = side_dir.join("n11_main_gemini_exact_handoff_20261203/root_late/REGISTERED_46_69.json");
    let reg = read_json(&reg_p)?;
    if reg["passed"].as_u64() != Some(24) {
        return Err("REGISTERED_46_69 passed != 24".to_string());
    }
    let shells = reg["shells"].as_object().ok_or("missing shells in REGISTERED_46_69")?;
    for e in 46..=69 {
        let s = shells
            .get(&e.to_string())
            .ok_or_else(|| format!("missing shell {e} in REGISTERED_46_69"))?;
        if parse_rat(req_str(s, "ordinary_E_minus_U", "registered shell")?)? <= zero
            || parse_rat(req_str(s, "first_min_normalized", "registered shell")?)? <= zero
            || parse_rat(req_str(s, "second_min_normalized", "registered shell")?)? <= zero
        {
            return Err(format!("non-positive bound in shell {e}"));
        }
        let f1 = lab_dir.join(req_str(s, "first", "registered shell")?);
        let f2 = lab_dir.join(req_str(s, "second", "registered shell")?);
        if sha256_file(&f1)? != req_str(s, "first_sha", "registered shell")?
            || sha256_file(&f2)? != req_str(s, "second_sha", "registered shell")?
        {
            return Err(format!("SHA mismatch in registered shell {e}"));
        }
    }
    println!("  [PASS] Band 5 `registered` [0.45, 0.69]: 24/24 shells (48 receipts) SHA & positivity verified");

    // 6. Band 6: november [69/100, 14630727/20000000] (6 segments)
    let nov_dir = side_dir.join("n11_side_whole_shell_073153635_exact_20261125");
    let nov_old_dir = side_dir.join("n11_main_exact_shell072_20261125");
    let nov = read_json(&nov_dir.join("COVERAGE.json"))?;
    if parse_rat(req_str(&nov, "U", "november COVERAGE")?)? != u_ref {
        return Err("november COVERAGE U mismatch".to_string());
    }
    if parse_rat(req_str(&nov, "physical_energy_above_U_strictly", "november COVERAGE")?)? < parse_rat("1/100000000")? {
        return Err("november margin < 10^-8".to_string());
    }
    let segs = nov["segments"].as_array().ok_or("missing segments in november COVERAGE")?;
    if segs.len() != 6 {
        return Err(format!("expected 6 november segments, got {}", segs.len()));
    }
    let mut nov_cur = parse_rat("69/100")?;
    for seg in segs {
        let slo = parse_rat(req_str(seg, "lo", "nov seg")?)?;
        let shi = parse_rat(req_str(seg, "hi", "nov seg")?)?;
        if slo != nov_cur || slo >= shi {
            return Err(format!("november segment seam error at [{slo}, {shi}]"));
        }
        nov_cur = shi;
        let r_rel = req_str(seg, "receipt", "nov seg")?;
        let exp_sha = req_str(seg, "sha", "nov seg")?;
        let cand1 = nov_dir.join(r_rel);
        let cand2 = nov_old_dir.join(r_rel);
        let fp = if cand1.exists() { cand1 } else { cand2 };
        if sha256_file(&fp)? != exp_sha {
            return Err(format!("november segment receipt SHA mismatch: {r_rel}"));
        }
        if let Some(m_s) = seg.get("minimum").and_then(|v| v.as_str()) {
            if parse_rat(m_s)? <= zero {
                return Err(format!("november segment non-positive minimum: {m_s}"));
            }
        }
    }
    if nov_cur != parse_rat("14630727/20000000")? {
        return Err(format!("november segments end at {nov_cur}"));
    }
    println!("  [PASS] Band 6 `november` [0.69, 0.73153635]: 6/6 segments seam & SHA verified");

    // 7. Band 7: bridge [14630727/20000000, 1170599/1600000]
    let anc_dir = side_dir.join("n11_main_root074_ancestors_exact_20261203");
    let br = read_json(&anc_dir.join("narrow_before/STATIONARY.json"))?;
    if parse_rat(req_str(&br, "U", "bridge STATIONARY")?)? != u_ref || br["stationary_X"].as_bool() != Some(true) {
        return Err("bridge STATIONARY premise mismatch".to_string());
    }
    let br_iv = br["interval"].as_array().ok_or("missing bridge interval")?;
    if parse_rat(br_iv[0].as_str().unwrap_or(""))? != parse_rat("14630727/20000000")?
        || parse_rat(br_iv[1].as_str().unwrap_or(""))? != parse_rat("1170599/1600000")?
    {
        return Err("bridge interval mismatch".to_string());
    }
    let cap_chain_sha = sha256_file(&anc_dir.join("cap/CAP_STATIONARY_CHAIN.json"))?;
    if req_str(&br, "stationary_cap_chain_sha", "bridge")? != cap_chain_sha {
        return Err("bridge stationary_cap_chain_sha mismatch".to_string());
    }
    println!("  [PASS] Band 7 `bridge` [0.73153635, 0.731624375]: geodesic stationary exclusion verified");

    // 8. Band 8: last [1170599/1600000, 37/50] — Part 1 (inside 27.07 deg cone) + Part 2 (8,192 exterior half-cells)
    let cone = read_json(&anc_dir.join("sector_inside/COMPLETE.json"))?;
    if parse_rat(req_str(&cone, "U", "sector_inside")?)? != u_ref
        || cone["original_grid_axis_matches"].as_bool() != Some(true)
        || parse_rat(req_str(&cone, "required_E_minus_U", "sector_inside")?)? < parse_rat("1/100000000")?
        || parse_rat(req_str(&cone, "containment_clearance_lower", "sector_inside")?)? <= zero
    {
        return Err("last band sector_inside check failed".to_string());
    }
    let c_iv = cone["root_radius"].as_array().ok_or("missing cone root_radius")?;
    if parse_rat(c_iv[0].as_str().unwrap_or(""))? != parse_rat("1170599/1600000")?
        || parse_rat(c_iv[1].as_str().unwrap_or(""))? != parse_rat("37/50")?
    {
        return Err("cone root_radius mismatch".to_string());
    }

    // Check JOINT_BUDGET_V4.json
    let v4 = read_json(&anc_dir.join("JOINT_BUDGET_V4.json"))?;
    if v4["records_not_passing_stored_budget"].as_u64() != Some(0)
        || v4["records_passing_stored_budget"].as_u64() != Some(405)
    {
        return Err("JOINT_BUDGET_V4 terminal budget check failed".to_string());
    }
    let w_ctrls = v4["weighted_controls"].as_array().ok_or("missing weighted_controls in V4")?;
    if w_ctrls.len() != 5 {
        return Err("expected 5 weighted_controls in JOINT_BUDGET_V4".to_string());
    }
    for wc in w_ctrls {
        if parse_rat(req_str(wc, "added_to_stored_terminal_DRS", "V4 control")?)? <= zero {
            return Err("non-positive control slack in JOINT_BUDGET_V4".to_string());
        }
    }

    // Verify exact 8,192-slot partition:
    // 3,235 (TARGET geometric) + 715 (TARGET existing_non_geometry)
    // + 448 (ADOPTED new energy) + 229 (ADOPTED new geometry) = 4,627
    // + 97 (compact_physical) + 3,468 (816 DRS sources) = 8,192
    let mut covered = [0u8; 8192];
    let target_p = anc_dir.join("residual_grid/TARGET.json");
    let target_sha = sha256_file(&target_p)?;
    let target = read_json(&target_p)?;
    let adopted = read_json(&anc_dir.join("residual_grid/ADOPTED.json"))?;
    if req_str(&adopted, "baseline_sha256", "ADOPTED")? != target_sha {
        return Err("ADOPTED baseline_sha256 != TARGET.json SHA".to_string());
    }
    let mut n_base_geom = 0usize;
    for s_val in target["geometric"].as_array().ok_or("missing TARGET.geometric")? {
        let slot_s = s_val.as_str().ok_or("bad TARGET.geometric slot")?;
        let idx = parse_slot(slot_s)?;
        if covered[idx] != 0 {
            return Err(format!("duplicate slot {slot_s} in TARGET.geometric"));
        }
        covered[idx] = 1;
        n_base_geom += 1;
    }
    let mut n_base_energy = 0usize;
    for s_val in target["existing_non_geometry"].as_array().ok_or("missing TARGET.existing_non_geometry")? {
        let slot_s = s_val.as_str().ok_or("bad TARGET.existing_non_geometry slot")?;
        let idx = parse_slot(slot_s)?;
        if covered[idx] != 0 {
            return Err(format!("overlap on slot {slot_s} in TARGET.existing_non_geometry"));
        }
        covered[idx] = 2;
        n_base_energy += 1;
    }
    if n_base_geom != 3235 || n_base_energy != 715 {
        return Err(format!("unexpected TARGET counts: {n_base_geom} + {n_base_energy}"));
    }

    // Verify all source_sha256 pins of ADOPTED.json
    let res_dir = anc_dir.join("residual_grid");
    for (rel_s, exp_sha_v) in adopted["source_sha256"].as_object().ok_or("missing ADOPTED.source_sha256")? {
        let fp = res_dir.join(rel_s);
        if sha256_file(&fp)? != exp_sha_v.as_str().unwrap_or("") {
            return Err(format!("ADOPTED source_sha256 mismatch: {rel_s}"));
        }
    }

    fn collect_slot_keys(v: &Value, ctx: &str) -> Result<std::collections::BTreeSet<String>, String> {
        if let Some(arr) = v.as_array() {
            Ok(arr.iter().map(|x| x.as_str().unwrap_or("").to_string()).collect())
        } else if let Some(obj) = v.as_object() {
            Ok(obj.keys().cloned().collect())
        } else {
            Err(format!("expected array or object for {ctx}"))
        }
    }

    // Verify the 3 geometry sub-audits (229 new geometry slots)
    let g_pass = read_json(&res_dir.join("GEOMETRY_PASS.json"))?;
    let g_pass_set = collect_slot_keys(&g_pass["passed"], "GEOMETRY_PASS.passed")?;
    let mut g_sub_union = std::collections::BTreeSet::new();
    for (fn_rel, key) in [
        ("energy_transfer/audit/SITE_AUDIT.json", "used_checks"),
        ("energy_transfer/audit/PATH_AUDIT.json", "checks"),
        ("energy_transfer/audit/MATCHING_AUDIT.json", "positive_slots"),
    ] {
        let sj = read_json(&res_dir.join(fn_rel))?;
        g_sub_union.extend(collect_slot_keys(&sj[key], fn_rel)?);
    }
    if g_sub_union != g_pass_set {
        return Err("GEOMETRY_PASS.passed != union of SITE/PATH/MATCHING audits".to_string());
    }

    // Verify the 5 energy transfer families (448 new energy slots)
    let cent_j = read_json(&res_dir.join("centroid_audit/AUDIT.json"))?;
    let mut fam_sets: std::collections::BTreeMap<&str, std::collections::BTreeSet<String>> =
        std::collections::BTreeMap::new();
    fam_sets.insert(
        "shared_centroid",
        collect_slot_keys(&cent_j["strict_certificates"], "strict_certificates")?,
    );
    let agg_j = read_json(&res_dir.join("energy_transfer/AGGREGATE_TRANSFER.json"))?;
    let de_set = collect_slot_keys(&agg_j["combined"], "AGGREGATE_TRANSFER.combined")?;
    let hyb_j = read_json(&res_dir.join("energy_transfer/HYBRID_TRANSFER.json"))?;
    let hy_set = collect_slot_keys(&hyb_j["combined"], "HYBRID_TRANSFER.combined")?;
    fam_sets.insert(
        "dense_with_geometry",
        hy_set.difference(&de_set).cloned().collect(),
    );
    fam_sets.insert("dense_transfer", de_set);

    let coarse_j = read_json(&res_dir.join("energy_transfer/audit/COARSE_AUDIT.json"))?;
    let mut coarse_set = std::collections::BTreeSet::new();
    for sn in collect_slot_keys(&coarse_j["sources"], "COARSE_AUDIT.sources")? {
        let rj = read_json(&res_dir.join(format!("coarse/{sn}/RESTRICTED.json")))?;
        if parse_rat(req_str(&rj["radial_halves"]["left"], "paid", "coarse left")?)? <= zero {
            return Err(format!("non-positive coarse left paid on {sn}"));
        }
        for id_v in rj["ids"].as_array().ok_or("missing coarse ids")? {
            coarse_set.insert(format!("{}:left", id_v.as_u64().ok_or("bad id")?));
        }
    }
    fam_sets.insert("coarse_radial", coarse_set);

    let snap_j = read_json(&anc_dir.join("terminals/transfer/snapshots/GEOM229_COMPACT_20261203_1911PST/AUDIT.json"))?;
    if snap_j["minimum_Q48"].as_i64().unwrap_or(0) <= 0 {
        return Err("GEOM229_COMPACT minimum_Q48 <= 0".to_string());
    }
    fam_sets.insert(
        "compact_transfer",
        snap_j["keys"]
            .as_array()
            .ok_or("missing compact keys")?
            .iter()
            .map(|v| v.as_str().unwrap_or("").to_string())
            .collect(),
    );

    let mut n_new_energy = 0usize;
    for (k, fam_v) in adopted["energy"].as_object().ok_or("missing ADOPTED.energy")? {
        let idx = parse_slot(k)?;
        if covered[idx] != 0 {
            return Err(format!("overlap on slot {k} in ADOPTED.energy"));
        }
        let fam = fam_v.as_str().ok_or("bad family str")?;
        let fset = fam_sets
            .get(fam)
            .ok_or_else(|| format!("unknown ADOPTED.energy family '{fam}'"))?;
        if !fset.contains(k) {
            return Err(format!("slot {k} missing from verified family '{fam}'"));
        }
        covered[idx] = 3;
        n_new_energy += 1;
    }
    let mut n_new_geom = 0usize;
    for k in adopted["geometry"].as_object().ok_or("missing ADOPTED.geometry")?.keys() {
        let idx = parse_slot(k)?;
        if covered[idx] != 0 {
            return Err(format!("overlap on slot {k} in ADOPTED.geometry"));
        }
        if !g_pass_set.contains(k) {
            return Err(format!("slot {k} in ADOPTED.geometry not in GEOMETRY_PASS.passed"));
        }
        covered[idx] = 4;
        n_new_geom += 1;
    }
    let n_adopted = n_base_geom + n_base_energy + n_new_energy + n_new_geom;
    if n_adopted != 4627 {
        return Err(format!("expected 4627 ADOPTED slots, got {n_adopted}"));
    }
    // Verify ADOPTED.pending (3,565) is the exact complement of the 4,627 slots
    let pend_arr = adopted["pending"].as_array().ok_or("missing ADOPTED.pending")?;
    if pend_arr.len() != 8192 - 4627 {
        return Err("ADOPTED.pending length != 3565".to_string());
    }
    for pv in pend_arr {
        let idx = parse_slot(pv.as_str().ok_or("bad pending str")?)?;
        if covered[idx] != 0 {
            return Err("ADOPTED.pending overlaps covered slot".to_string());
        }
    }

    let live = read_json(&anc_dir.join("residual_grid/original_full_replay/LIVE_CERTIFICATES.json"))?;
    let mut n_compact = 0usize;
    for (k, v) in live["compact_physical"].as_object().ok_or("missing compact_physical")? {
        let idx = parse_slot(k)?;
        if covered[idx] != 0 {
            return Err(format!("overlap on slot {k} in compact_physical"));
        }
        if parse_rat(req_str(v, "lower", "compact_physical")?)? <= zero {
            return Err(format!("non-positive lower in compact_physical {k}"));
        }
        covered[idx] = 2;
        n_compact += 1;
    }
    if n_compact != 97 {
        return Err(format!("expected 97 compact_physical slots, got {n_compact}"));
    }

    let queue_p = anc_dir.join("residual_grid/replay_original_drs/QUEUE.json");
    let frozen_p = anc_dir.join("residual_grid/replay_original_drs/FROZEN_FINAL.json");
    let queue_sha = sha256_file(&queue_p)?;
    let queue = read_json(&queue_p)?;
    let frozen = read_json(&frozen_p)?;
    if let Some(sq) = frozen.get("source_queue_sha256").and_then(|x| x.as_str()) {
        if sq != queue_sha {
            return Err("FROZEN_FINAL source_queue_sha256 mismatch".to_string());
        }
    }
    if !frozen["without_positive_physical"].as_object().map(|o| o.is_empty()).unwrap_or(false) {
        return Err("FROZEN_FINAL has entries without positive physical lower bound".to_string());
    }
    let phys_rows = frozen["physical_rows"].as_object().ok_or("missing physical_rows in FROZEN_FINAL")?;
    let q_rows = queue["rows"].as_array().ok_or("missing rows in QUEUE")?;
    if phys_rows.len() != 816 || q_rows.len() != 816 {
        return Err(format!("expected 816 DRS rows, got {} / {}", q_rows.len(), phys_rows.len()));
    }
    let mut n_drs = 0usize;
    let mut min_drs: Option<Rat> = None;
    for qr in q_rows {
        let name = req_str(qr, "name", "QUEUE row")?;
        let pr = phys_rows
            .get(name)
            .ok_or_else(|| format!("missing '{name}' in FROZEN_FINAL.physical_rows"))?;
        let pl = parse_rat(req_str(pr, "physical_lower", "FROZEN_FINAL row")?)?;
        if pl <= zero {
            return Err(format!("non-positive physical_lower on DRS source {name}: {pl}"));
        }
        min_drs = Some(match min_drs {
            None => pl,
            Some(cur) => if pl < cur { pl } else { cur },
        });
        let pend = qr["pending"].as_array().ok_or("missing pending in QUEUE row")?;
        if pr["half_count"].as_u64() != Some(pend.len() as u64) {
            return Err(format!("half_count mismatch on {name}"));
        }
        for s_val in pend {
            let slot_s = s_val.as_str().ok_or("bad pending slot string")?;
            let idx = parse_slot(slot_s)?;
            if covered[idx] != 0 {
                return Err(format!("overlap on DRS slot {slot_s} in {name}"));
            }
            covered[idx] = 3;
            n_drs += 1;
        }
    }
    if n_drs != 3468 {
        return Err(format!("expected 3468 DRS slots, got {n_drs}"));
    }
    let uncovered = covered.iter().filter(|&&c| c == 0).count();
    if uncovered != 0 {
        return Err(format!("{uncovered} of 8192 exterior half-cells uncovered!"));
    }
    println!(
        "  [PASS] Band 8 `last` [0.731624375, 0.74]: cone inside + disjoint 8,192/8,192 exterior partition (4,627 + 97 + 3,468) verified ({:.3}s)",
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}
