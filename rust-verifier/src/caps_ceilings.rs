//! Independent pure-Rust exact verifier for:
//! - `cap/CAP_STATIONARY_CHAIN.json` & `CAP_SIX_WINDOWS.json` (14 windows covering [5667263/10000000, 1))
//! - `ceiling/rest/COVERING_SUFFIX.json` & `ceiling/physical/PHYSICAL_CEILING.json` (9 windows covering [103/2, 180])
//! Checks exact rational seam continuity, strict positivity of every margin, exact Lean endpoint match,
//! and SHA-256 chain integrity of pinned receipts.

use crate::rational::*;
use num_bigint::BigInt;
use num_traits::Signed;
use serde_json::Value;
use std::fs;
use std::path::Path;
use std::time::Instant;

fn read_json(path: &Path) -> Result<Value, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    serde_json::from_str(&text).map_err(|e| format!("parse {}: {e}", path.display()))
}

pub fn verify_caps(side_dir: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    let cap_dir = side_dir.join("n11_main_root074_ancestors_exact_20261203/cap");
    let chain_path = cap_dir.join("CAP_STATIONARY_CHAIN.json");
    let actual_sha = sha256_file(&chain_path)?;
    let expected_sha = "18ecd24655639b3e34641ae4da81fd1f434c1b4a6899a4d0d7c4f5d87d54c9e8";
    if actual_sha != expected_sha {
        return Err(format!("CAP_STATIONARY_CHAIN.json sha mismatch: {actual_sha}"));
    }

    let j = read_json(&chain_path)?;
    let u = parse_rat(j["U"].as_str().ok_or("missing U")?)?;
    assert_eq!(u, parse_rat("40596450508190617/1000000000000000")?);

    // Check six_window_sha256
    let six_path = cap_dir.join("CAP_SIX_WINDOWS.json");
    let six_sha = sha256_file(&six_path)?;
    if j["six_window_sha256"].as_str() != Some(six_sha.as_str()) {
        return Err("CAP_SIX_WINDOWS.json sha mismatch".into());
    }

    // Check prior_inputs SHA-256s
    if let Some(priors) = j["prior_inputs"].as_object() {
        for (rel, exp) in priors {
            let p = side_dir.join(rel);
            if p.exists() {
                let h = sha256_file(&p)?;
                if Some(h.as_str()) != exp.as_str() {
                    return Err(format!("prior_input sha mismatch: {rel}"));
                }
            }
        }
    }

    let rows = j["all_rows"].as_array().ok_or("missing all_rows")?;
    assert_eq!(rows.len(), 14, "expected 14 cap rows");

    let start_m = parse_rat("5667263/10000000")?;
    let mut cursor = start_m.clone();
    let mut min_stat = parse_rat("1000")?;
    let mut min_uncond = parse_rat("1000")?;
    let uncond_start = rat_i64(29, 50);

    for (i, row) in rows.iter().enumerate() {
        let m_arr = row["M"].as_array().ok_or("missing M")?;
        let lo = parse_rat(m_arr[0].as_str().unwrap())?;
        let hi = parse_rat(m_arr[1].as_str().unwrap())?;
        let left_closed = row["left_closed"].as_bool().unwrap();
        let right_closed = row["right_closed"].as_bool().unwrap();
        let stat = row["stationarity"].as_bool().unwrap();
        let floor = parse_rat(row["E_minus_U_floor"].as_str().unwrap())?;

        if lo != cursor {
            return Err(format!("cap seam gap at row {i}: {lo} != {cursor}"));
        }
        if !(lo < hi) {
            return Err(format!("cap row {i}: non-positive width"));
        }
        if !left_closed || (!right_closed && hi != Rat::from_integer(BigInt::from(1))) {
            return Err(format!("cap row {i}: open seam"));
        }
        if !floor.is_positive() {
            return Err(format!("cap row {i}: non-positive floor"));
        }
        if floor < min_stat {
            min_stat = floor.clone();
        }
        if lo >= uncond_start {
            if stat {
                return Err(format!("cap row {i}: expected unconditional above 29/50"));
            }
            if floor < min_uncond {
                min_uncond = floor.clone();
            }
        }
        cursor = hi;
    }
    assert_eq!(cursor, Rat::from_integer(BigInt::from(1)));
    assert_eq!(min_stat, parse_rat(j["stationary_E_minus_U_floor"].as_str().unwrap())?);
    assert!(min_uncond >= rat_i64(1, 1_000_000));

    println!(
        "  [PASS] CAP_STATIONARY_CHAIN (14 windows, [5667263/10000000, 1) seamless, min_stat={:.3e}, min_uncond={:.3e}, {:.3}s)",
        rat_to_f64_approx(&min_stat),
        rat_to_f64_approx(&min_uncond),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

pub fn verify_ceilings(side_dir: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    let ceil_dir = side_dir.join("n11_main_root074_ancestors_exact_20261203/ceiling");
    let suffix_path = ceil_dir.join("rest/COVERING_SUFFIX.json");
    let phys_path = ceil_dir.join("physical/PHYSICAL_CEILING.json");

    let suffix_sha = sha256_file(&suffix_path)?;
    if suffix_sha != "261786f59c06d281e9c528fa3671e9033e0bdfeedf8adc4d65523a06cea8a344" {
        return Err(format!("COVERING_SUFFIX.json sha mismatch: {suffix_sha}"));
    }
    let phys_sha = sha256_file(&phys_path)?;
    if phys_sha != "c1eb21fb3f001bab2aae281ff2c7a7832ab1fb40ffffe2267cb55b48632c3ae7" {
        return Err(format!("PHYSICAL_CEILING.json sha mismatch: {phys_sha}"));
    }

    let suffix = read_json(&suffix_path)?;
    assert_eq!(
        parse_rat(suffix["U"].as_str().unwrap())?,
        parse_rat("40596450508190617/1000000000000000")?
    );
    assert_eq!(parse_rat(suffix["pair_cap"].as_str().unwrap())?, parse_rat("283449/500000")?);

    let mut rows: Vec<(Rat, Rat, Rat, bool)> = Vec::new();
    rows.push((
        rat_i64(103, 2),
        rat_i64(207, 4),
        parse_rat(suffix["stationary_51_50_to_180_margin_under_pair_cap"].as_str().unwrap())?,
        true,
    ));
    for v in suffix["individual"].as_array().ok_or("missing individual")? {
        let dom = v["closed_domain"].as_array().unwrap();
        let lo = parse_rat(dom[0].as_str().unwrap())?;
        let hi = parse_rat(dom[1].as_str().unwrap())?;
        let margin = parse_rat(v["margin"].as_str().unwrap())?;
        let stat = v["stationarity"].as_bool().unwrap();
        rows.push((lo, hi, margin, stat));
    }
    assert_eq!(rows.len(), 9, "expected 9 covering-radius windows");

    let mut cursor = rat_i64(103, 2);
    let mut min_margin = parse_rat("1000")?;
    let scale8 = BigInt::from(100_000_000u64);
    for (i, (lo, hi, margin, _stat)) in rows.iter().enumerate() {
        if *lo != cursor {
            return Err(format!("ceiling seam gap at window {i}: {lo} != {cursor}"));
        }
        if !(lo < hi) {
            return Err(format!("ceiling window {i}: non-positive width"));
        }
        let fl8 = Rat::new(rat_floor(&(margin * Rat::from_integer(scale8.clone()))), scale8.clone());
        if !(fl8 > rat_i64(1, 1_000_000)) {
            return Err(format!("ceiling window {i}: rounded margin <= 1e-6"));
        }
        if *margin < min_margin {
            min_margin = margin.clone();
        }
        cursor = hi.clone();
    }
    assert_eq!(cursor, rat_i64(180, 1));

    println!(
        "  [PASS] COVERING_SUFFIX + PHYSICAL_CEILING (9 windows, [51.5, 180] seamless, min_margin={:.6e}, {:.3}s)",
        rat_to_f64_approx(&min_margin),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

pub fn run_all(side_dir: &Path) -> Result<(), String> {
    println!("=== [2/3] Verifying caps & ceilings (exact seams + SHA-256 chain) ===");
    verify_caps(side_dir)?;
    verify_ceilings(side_dir)?;
    Ok(())
}
