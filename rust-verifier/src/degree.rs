//! Independent pure-Rust exact verifier for `degree7_only/`:
//! 1. High-degree spherical geometry (degrees 9 and 10)
//! 2. Full 193^3 Chebyshev integer grid angle enclosure (degrees 7 and 8, parallelized via rayon)
//! 3. Full 2D Chebyshev reciprocal/inverse-sine grid enclosures (`RECIP_7.json`, `RECIP_8.json`)
//! 4. Exact CSC sparse column contraction directly on `PENCIL.npz` and `SOLUTION.npz`
//!    (`CORE_7/8.json`, `PHYSICAL_7/8.json`, `DEGREE_BOUND.json`, SHA-256 chain)

use crate::npy::{load_npz, CscMatrix};
use crate::rational::*;
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use rayon::prelude::*;
use serde_json::Value;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::time::Instant;

fn read_json(path: &Path) -> Result<Value, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    serde_json::from_str(&text).map_err(|e| format!("parse {}: {e}", path.display()))
}

fn floor_div_i64(a: i64, b: i64) -> i64 {
    a.div_euclid(b)
}

fn ceil_div_i64(a: i64, b: i64) -> i64 {
    -((-a).div_euclid(b))
}

fn floor_div_i128(a: i128, b: i128) -> i128 {
    a.div_euclid(b)
}

fn ceil_div_i128(a: i128, b: i128) -> i128 {
    -((-a).div_euclid(b))
}

/// 1. Independently verify degrees 9 and 10 spherical geometry bounds (`HIGH_DEGREES.json`).
pub fn verify_high_degrees(deg_dir: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    let pi = pi_bounds();
    let m = parse_rat("283449/500000")?;
    let r_upper = rat_i64(103, 2);

    let gr = cos_deg_bounds(&r_upper, &pi);
    let one = Rat::one();
    let s2max = &one - &gr.0 * &gr.0;
    let a = (&one - &m) / rat_i64(2, 1);
    let ds2 = rat_i64(4, 1) * &a * (&one - &a / &s2max);
    let h = (&m * &m) / (&one - &m * &m) * (&ds2 / (&one - &ds2));

    let c39 = cos_deg_bounds(&rat_i64(39, 1), &pi);
    let c131 = cos_deg_bounds(&rat_i64(131, 1), &pi);
    let c55 = cos_deg_bounds(&rat_i64(55, 1), &pi);
    let c24 = cos_deg_bounds(&rat_i64(24, 1), &pi);
    let c49 = cos_deg_bounds(&rat_i64(49, 1), &pi);

    if !(ds2.is_positive() && ds2 < one) {
        return Err("high_degrees: ds2 out of (0,1)".into());
    }
    if !(h < &c39.0 * &c39.0) {
        return Err("high_degrees: cos^2(min gap) >= cos^2(39 deg)".into());
    }
    let q = rat_i64(2, 1) * (&one - &m) / (&one + &m) * (&gr.0 * &gr.0) / &s2max - &one;
    if !(q > c131.1) {
        return Err("high_degrees: cos(max gap) <= cos(131 deg)".into());
    }
    if !(m < c55.0) {
        return Err("high_degrees: M >= cos(55 deg)".into());
    }
    let mx = rat_i64(1, 2) * (&one - &c24.0);
    let target = rat_i64(1, 2) * (&one - &c49.0);
    let slack = &a - &mx - &target;
    if !slack.is_positive() {
        return Err("high_degrees: same-half sin^2 slack <= 0".into());
    }
    // Degree 9: 8 * 39 + 49 = 361 > 360
    assert!(8 * 39 + 49 > 360);
    // Degree 10: 2 * R = 103 < 180 - R = 128.5
    assert!(rat_i64(2, 1) * &r_upper < rat_i64(180, 1) - &r_upper);

    // Cross-check against archived HIGH_DEGREES.json
    let archived = read_json(&deg_dir.join("HIGH_DEGREES.json"))?;
    assert_eq!(archived["face_gap_lower_deg"].as_i64(), Some(39));
    assert_eq!(archived["face_gap_upper_deg"].as_i64(), Some(131));
    assert_eq!(archived["same_half_gap_lower_deg"].as_i64(), Some(49));
    assert_eq!(parse_rat(archived["R_upper"].as_str().unwrap())?, r_upper);
    assert_eq!(parse_rat(archived["M"].as_str().unwrap())?, m);

    println!(
        "  [PASS] degree 9 & 10 pure spherical-trig bounds (slack={:.6e}, {:.3}s)",
        rat_to_f64_approx(&slack),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

/// Build the 108-bit exact integer cosine lookup table on `[0, π]` with `NN = 2^15` steps,
/// matching `angle_cert.py::angular_lut()`.
fn build_angular_lut(pi: &(Rat, Rat)) -> (Vec<i64>, Vec<i64>) {
    let s0: BigInt = BigInt::one() << 26;
    let nn: usize = 1 << 15;
    let l: BigInt = BigInt::one() << 108;
    let nn_rat = Rat::from_integer(BigInt::from(nn as u64));
    let d_lo = &pi.0 / &nn_rat;
    let d_hi = &pi.1 / &nn_rat;

    let vals = |x: &Rat| -> (Rat, Rat, Rat, Rat) {
        let mut cv = Rat::zero();
        let mut ss = Rat::zero();
        let mut fact = BigInt::one();
        let mut xp = Rat::one();
        for i in 0..6u64 {
            let term_c = &xp / Rat::from_integer(fact.clone());
            if i % 2 == 0 { cv += term_c; } else { cv -= term_c; }
            xp *= x;
            fact *= 2 * i + 1;
            let term_s = &xp / Rat::from_integer(fact.clone());
            if i % 2 == 0 { ss += term_s; } else { ss -= term_s; }
            xp *= x;
            fact *= 2 * i + 2;
        }
        let rem_c = &xp / Rat::from_integer(fact.clone());
        let rem_s = (&xp * x) / Rat::from_integer(&fact * BigInt::from(13u64));
        (cv.clone(), cv + rem_c, ss.clone(), ss + rem_s)
    };
    let (ca, _cb, _sa, sb) = vals(&d_hi);
    let (_cc, cd0, sc, _sd) = vals(&d_lo);
    let l_rat = Rat::from_integer(l.clone());
    let ci = rat_floor(&(&ca * &l_rat));
    let si = rat_floor(&(&sc * &l_rat));
    assert!(&cd0 * &l_rat <= Rat::from_integer(&ci + BigInt::from(2)));
    assert!(&sb * &l_rat <= Rat::from_integer(&si + BigInt::from(2)));

    let mut x = l.clone();
    let mut y = BigInt::zero();
    let four_l2 = BigInt::from(4u64) * &l * &l;
    let mut ul = Vec::with_capacity(nn + 1);
    let mut uh = Vec::with_capacity(nn + 1);
    for i in 0..=nn {
        let er = BigInt::from(8u64 * (i as u64));
        assert!(&x * &x + &y * &y <= four_l2);
        let lo_num = (&x - &er) * &s0;
        let hi_num = (&x + &er) * &s0;
        let lo_q = rat_floor(&Rat::new(lo_num, l.clone())).to_i64().unwrap();
        let hi_q = rat_ceil(&Rat::new(hi_num, l.clone())).to_i64().unwrap();
        ul.push(lo_q);
        uh.push(hi_q);
        let nx = rat_floor(&Rat::new(&ci * &x - &si * &y, l.clone()));
        let ny = rat_floor(&Rat::new(&si * &x + &ci * &y, l.clone()));
        x = nx;
        y = ny;
    }
    // Suffix max of ul, negated -> neglo; prefix min of uh, negated -> neghi
    let mut neglo = vec![0i64; nn + 1];
    let mut cur = i64::MIN;
    for i in (0..=nn).rev() {
        if ul[i] > cur { cur = ul[i]; }
        neglo[i] = -cur;
    }
    let mut neghi = vec![0i64; nn + 1];
    let mut cur_min = i64::MAX;
    for i in 0..=nn {
        if uh[i] < cur_min { cur_min = uh[i]; }
        neghi[i] = -cur_min;
    }
    (neglo, neghi)
}

/// 3D Chebyshev polynomial multiplication helper for degree-8 composition.
type Poly3 = HashMap<(usize, usize, usize), Rat>;

fn poly_add(a: &Poly3, sa: &Rat, b: &Poly3, sb: &Rat) -> Poly3 {
    let mut out = HashMap::new();
    for (&k, v) in a {
        let nv = v * sa;
        if !nv.is_zero() { *out.entry(k).or_insert_with(Rat::zero) += nv; }
    }
    for (&k, v) in b {
        let nv = v * sb;
        if !nv.is_zero() { *out.entry(k).or_insert_with(Rat::zero) += nv; }
    }
    out.retain(|_, v| !v.is_zero());
    out
}

fn poly_mul(a: &Poly3, b: &Poly3) -> Poly3 {
    let mut out = HashMap::new();
    let half = rat_i64(1, 2);
    for (&(i1, j1, k1), v1) in a {
        for (&(i2, j2, k2), v2) in b {
            // Product of Chebyshev T_p * T_q = (T_{p+q} + T_{|p-q|}) / 2
            let prod = v1 * v2;
            let is = [i1 + i2, i1.abs_diff(i2)];
            let js = [j1 + j2, j1.abs_diff(j2)];
            let ks = [k1 + k2, k1.abs_diff(k2)];
            let w = &prod * &half * &half * &half;
            for &ii in &is {
                for &jj in &js {
                    for &kk in &ks {
                        *out.entry((ii, jj, kk)).or_insert_with(Rat::zero) += &w;
                    }
                }
            }
        }
    }
    out.retain(|_, v| !v.is_zero());
    out
}

fn build_angle_poly(k: usize, fp: &Path, lo: &Rat, hi: &Rat) -> Result<Poly3, String> {
    let json = read_json(fp)?;
    let terms = json["terms"].as_array().ok_or("missing terms")?;
    if k == 7 {
        let mut d: Poly3 = HashMap::new();
        for t in terms {
            let arr = t.as_array().ok_or("bad term")?;
            let i = arr[0].as_u64().unwrap() as usize;
            let j = arr[1].as_u64().unwrap() as usize;
            let n = arr[2].as_u64().unwrap() as usize;
            let w = rat_from_f64(arr[3].as_f64().unwrap())? / rat_i64(2, 1);
            *d.entry((i, j, n)).or_insert_with(Rat::zero) += &w;
            *d.entry((j, i, n)).or_insert_with(Rat::zero) += &w;
        }
        d.retain(|_, v| !v.is_zero());
        return Ok(d);
    }
    // k == 8: compose u, v, t - u*v into Chebyshev basis
    let one = Rat::one();
    let half = rat_i64(1, 2);
    let c = (lo + hi) * &half;
    let r = (hi - lo) * &half;
    let p_one: Poly3 = [((0, 0, 0), one.clone())].into_iter().collect();
    let mk_lin = |coord: usize| -> Poly3 {
        let mut m = HashMap::new();
        m.insert((0, 0, 0), c.clone());
        let key = match coord { 0 => (1, 0, 0), 1 => (0, 1, 0), _ => (0, 0, 1) };
        m.insert(key, r.clone());
        m
    };
    let x = mk_lin(0);
    let y = mk_lin(1);
    let t = mk_lin(2);
    let xy = poly_mul(&x, &y);
    let z = poly_add(&t, &one, &xy, &-one.clone());

    let powers = |base: &Poly3| -> Vec<Poly3> {
        let mut v = vec![p_one.clone()];
        for _ in 0..6 {
            let next = poly_mul(v.last().unwrap(), base);
            v.push(next);
        }
        v
    };
    let xp = powers(&x);
    let yp = powers(&y);
    let zp = powers(&z);
    let mut acc: Poly3 = HashMap::new();
    for term in terms {
        let arr = term.as_array().ok_or("bad term")?;
        let i = arr[0].as_u64().unwrap() as usize;
        let j = arr[1].as_u64().unwrap() as usize;
        let n = arr[2].as_u64().unwrap() as usize;
        let w = rat_from_f64(arr[3].as_f64().unwrap())?;
        let sym = poly_add(&poly_mul(&xp[i], &yp[j]), &half, &poly_mul(&xp[j], &yp[i]), &half);
        let prod = poly_mul(&sym, &zp[n]);
        acc = poly_add(&acc, &one, &prod, &w);
    }
    Ok(acc)
}

/// 2. Independently verify the 193^3 Chebyshev integer grid angle enclosures (`ANGLE_7.json`, `ANGLE_8.json`).
pub fn verify_angle_grid(side_dir: &Path, deg_dir: &Path, k: usize) -> Result<(), String> {
    let t0 = Instant::now();
    let pi = pi_bounds();
    let (r_deg, fp) = if k == 7 {
        (
            53.25f64,
            side_dir.join("n11_side_delaunay_degree7_window_float_20261129/star/facefit_R53.25_h4_n193.json"),
        )
    } else {
        (
            55.0f64,
            side_dir.join("n11_side_delaunay_marked_cap_degree7_float_20261129/degree7/angle_R55_h3.json"),
        )
    };
    let archived = read_json(&deg_dir.join(format!("ANGLE_{k}.json")))?;
    let fp_sha = sha256_file(&fp)?;
    if archived["archive_terms_sha"].as_str() != Some(fp_sha.as_str()) {
        return Err(format!("ANGLE_{k}: archive_terms_sha mismatch"));
    }

    let s = rat_from_f64((2.0 * r_deg.to_radians()).cos())?;
    let m0 = rat_from_f64(0.566898f64)?;
    let m_exact = parse_rat("283449/500000")?;
    assert!(s < cos_deg_bounds(&rat_i64(103, 1), &pi).0 && m0 >= m_exact);

    let half = rat_i64(1, 2);
    let c = (&s + &m0) * &half;
    let r = (&m0 - &s) * &half;
    let pol = build_angle_poly(k, &fp, &s, &m0)?;

    let n: usize = 193;
    let n_minus_1: i64 = (n - 1) as i64;
    let s0: i64 = 1 << 26;
    let nn: i64 = 1 << 15;

    // Curvature & multilinear pad (exact rational)
    let a = rat_i64(3, 5);
    let om = Rat::one() - &a * &a;
    let du = &r * (&a * &a + &a) / (&om * &om);
    let dt = &r / &om;
    let duu = &r * &r * (&a / (&om * &om) + rat_i64(3, 1) * &a * (&a * &a + &a) / (&om * &om * &om));
    let buf = (rat_i64(2, 1) * &du + &dt) * rat_i64(2, n_minus_1);
    let a0 = cos_deg_bounds(&rat_i64(131, 1), &pi).0 - &buf;
    let b0 = cos_deg_bounds(&rat_i64(39, 1), &pi).1 + &buf;
    let mx = if a0.abs() > b0.abs() { a0.abs() } else { b0.abs() };
    let hv = rat_i64(57, 100);
    assert!(&hv * &hv < Rat::one() - &mx * &mx);
    let f2 = rat_i64(2, 1) * &duu / &hv
        + &mx * (rat_i64(2, 1) * &du * &du + &dt * &dt) / (&hv * &hv * &hv);

    let deg = pol.keys().map(|&(i, j, h)| i.max(j).max(h)).max().unwrap_or(0);
    let mut p2 = Rat::zero();
    let mut norm = Rat::zero();
    for (&(i, j, h), w) in &pol {
        let aw = w.abs();
        norm += &aw;
        let coeff_sum: i64 = [i, j, h]
            .iter()
            .map(|&v| {
                let v = v as i64;
                (v * v * v * v - v * v) / 3
            })
            .sum();
        p2 += &aw * Rat::from_integer(BigInt::from(coeff_sum));
    }
    let pad = rat_i64(4, n_minus_1 * n_minus_1 * 8) * (&f2 + &p2);

    // Fixed-point rounding error bound `er`
    let mut er: i64 = pol.len() as i64;
    for dim in [2u32, 1, 0] {
        let term = rat_ceil(&(&norm + Rat::new(BigInt::from(er), BigInt::from(s0))))
            .to_i64()
            .unwrap();
        er += term + ((deg + 1) as i64).pow(dim);
    }
    assert!(
        (&norm + Rat::new(BigInt::from(er), BigInt::from(s0)))
            * Rat::from_integer(BigInt::from(s0) * BigInt::from(s0))
            < Rat::from_integer(BigInt::one() << 62)
    );

    // Build Chebyshev grid table T[n][deg+1] and coefficient tensor co[deg+1][deg+1][deg+1]
    let d1 = deg + 1;
    let mut grid = Vec::with_capacity(n);
    let mut t_mat = vec![0i64; n * d1];
    for idx in 0..n {
        let g = rat_i64(2 * (idx as i64), n_minus_1) - Rat::one();
        let mut row = vec![Rat::one(), g.clone()];
        for _ in 2..d1 {
            let len = row.len();
            let nxt = rat_i64(2, 1) * &g * &row[len - 1] - &row[len - 2];
            row.push(nxt);
        }
        for p in 0..d1 {
            t_mat[idx * d1 + p] = floor_scaled_i64(&row[p], s0);
        }
        grid.push(g);
    }
    let mut co = vec![0i64; d1 * d1 * d1];
    for (&(i, j, h), w) in &pol {
        co[(i * d1 + j) * d1 + h] = floor_scaled_i64(w, s0);
    }

    // 3-mode tensor contraction: X[i, a, b] = floor((sum_p T[i,p] * co[p,a,b]) / s0)
    let mut x_ten = vec![0i64; n * d1 * d1];
    for i in 0..n {
        for a_idx in 0..d1 {
            for b_idx in 0..d1 {
                let mut acc: i128 = 0;
                for p in 0..d1 {
                    acc += (t_mat[i * d1 + p] as i128) * (co[(p * d1 + a_idx) * d1 + b_idx] as i128);
                }
                x_ten[(i * d1 + a_idx) * d1 + b_idx] = floor_div_i128(acc, s0 as i128) as i64;
            }
        }
    }
    // Y[i, j, b] = floor((sum_a X[i, a, b] * T[j, a]) / s0)
    let mut y_ten = vec![0i64; n * n * d1];
    y_ten.par_chunks_mut(n * d1).enumerate().for_each(|(i, y_slice)| {
        for j in 0..n {
            for b_idx in 0..d1 {
                let mut acc: i128 = 0;
                for a_idx in 0..d1 {
                    acc += (x_ten[(i * d1 + a_idx) * d1 + b_idx] as i128) * (t_mat[j * d1 + a_idx] as i128);
                }
                y_slice[j * d1 + b_idx] = floor_div_i128(acc, s0 as i128) as i64;
            }
        }
    });

    // Precompute uu, dl, dh, ul, uh
    let uu: Vec<Rat> = grid.iter().map(|g| &c + &r * g).collect();
    let mut dl = vec![0i64; n * n];
    let mut dh = vec![0i64; n * n];
    let mut ul = vec![0i64; n * n];
    let mut uh = vec![0i64; n * n];
    for i in 0..n {
        for z in i..n {
            let s2 = (Rat::one() - &uu[i] * &uu[i]) * (Rat::one() - &uu[z] * &uu[z]);
            let val = sqrt_floor_scaled(&s2, s0);
            let prod = &uu[i] * &uu[z];
            let p_lo = floor_scaled_i64(&prod, s0);
            let p_hi = ceil_scaled_i64(&prod, s0);
            dl[i * n + z] = val;
            dl[z * n + i] = val;
            dh[i * n + z] = val + 1;
            dh[z * n + i] = val + 1;
            ul[i * n + z] = p_lo;
            ul[z * n + i] = p_lo;
            uh[i * n + z] = p_hi;
            uh[z * n + i] = p_hi;
        }
    }

    let (neglo, neghi) = build_angular_lut(&pi);
    let pil = floor_scaled_i64(&pi.0, s0);
    let pih = ceil_scaled_i64(&pi.1, s0);
    let lo_i = floor_scaled_i64(&a0, s0);
    let hi_i = ceil_scaled_i64(&b0, s0);

    // Parallel scan across all 193 t-slices (7.18M grid corners!)
    let (total_corners, min_low, max_high) = (0..n)
        .into_par_iter()
        .map(|t_idx| {
            let t_fl = floor_scaled_i64(&uu[t_idx], s0);
            let t_cl = ceil_scaled_i64(&uu[t_idx], s0);
            let t_row = &t_mat[t_idx * d1..(t_idx + 1) * d1];
            let mut count: usize = 0;
            let mut local_low = i64::MAX;
            let mut local_high = i64::MIN;
            for i in 0..n {
                for j in 0..n {
                    let idx2 = i * n + j;
                    let ll = t_fl - uh[idx2];
                    let hh = t_cl - ul[idx2];
                    let den_l = if ll < 0 { dl[idx2] } else { dh[idx2] };
                    let den_h = if hh < 0 { dh[idx2] } else { dl[idx2] };
                    let l = floor_div_i128((ll as i128) * (s0 as i128), den_l as i128) as i64;
                    let h = ceil_div_i128((hh as i128) * (s0 as i128), den_h as i128) as i64;
                    if h >= lo_i && l <= hi_i {
                        count += 1;
                        // Evaluate V[i, j, t_idx]
                        let y_base = (i * n + j) * d1;
                        let mut acc: i128 = 0;
                        for b_idx in 0..d1 {
                            acc += (y_ten[y_base + b_idx] as i128) * (t_row[b_idx] as i128);
                        }
                        let v_val = floor_div_i128(acc, s0 as i128) as i64;
                        // searchsorted(neglo, -h, left) - 1
                        let pos_l = neglo.partition_point(|&x| x < -h);
                        let jl = if pos_l == 0 { 0i64 } else { (pos_l - 1) as i64 };
                        // searchsorted(neghi, -l, right)
                        let pos_h = neghi.partition_point(|&x| x <= -l);
                        let jh = (pos_h.min(nn as usize)) as i64;
                        let low0 = (v_val - er) - ceil_div_i64(jh * pih, nn);
                        let hi0 = (v_val + er) - floor_div_i64(jl * pil, nn);
                        if low0 < local_low { local_low = low0; }
                        if hi0 > local_high { local_high = hi0; }
                    }
                }
            }
            (count, local_low, local_high)
        })
        .reduce(
            || (0usize, i64::MAX, i64::MIN),
            |(c1, l1, h1), (c2, l2, h2)| (c1 + c2, l1.min(l2), h1.max(h2)),
        );

    let lo_rat = Rat::new(BigInt::from(min_low), BigInt::from(s0)) - &pad;
    let hi_rat = Rat::new(BigInt::from(max_high), BigInt::from(s0)) + &pad;
    assert!(lo_rat < hi_rat && er < s0 / 200 && total_corners > 10000);

    // Compare against archived ANGLE_k.json
    let arch_iv = archived["poly_minus_actual_angle"].as_array().unwrap();
    let arch_lo = parse_rat(arch_iv[0].as_str().unwrap())?;
    let arch_hi = parse_rat(arch_iv[1].as_str().unwrap())?;
    // Because Machin pi precision is >= 100 bits, our independent interval must match or be tighter
    let tol = rat_i64(1, 10_000_000);
    if !((&lo_rat - &arch_lo).abs() < tol && (&hi_rat - &arch_hi).abs() < tol) {
        return Err(format!(
            "ANGLE_{k}: interval mismatch: rust=[{:.8}, {:.8}] vs archive=[{:.8}, {:.8}]",
            rat_to_f64_approx(&lo_rat),
            rat_to_f64_approx(&hi_rat),
            rat_to_f64_approx(&arch_lo),
            rat_to_f64_approx(&arch_hi)
        ));
    }
    println!(
        "  [PASS] degree {k} 193^3 angle grid ({total_corners} corners, [{:.6}, {:.6}], {:.3}s)",
        rat_to_f64_approx(&lo_rat),
        rat_to_f64_approx(&hi_rat),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

/// 3. Independently verify all 2D Chebyshev reciprocal/inverse-sine enclosures (`RECIP_7.json`, `RECIP_8.json`).
pub fn verify_reciprocal(deg_dir: &Path, k: usize) -> Result<(), String> {
    let t0 = Instant::now();
    let r_deg = if k == 7 { 53.25f64 } else { 55.0f64 };
    let lo = rat_from_f64((2.0 * r_deg.to_radians()).cos())?;
    let hi = rat_from_f64(0.566898f64)?;
    let half = rat_i64(1, 2);
    let c = (&lo + &hi) * &half;
    let r = (&hi - &lo) * &half;
    let s: i64 = 1 << 26;

    let rec_json = read_json(&deg_dir.join(format!("RECIP_{k}.json")))?;
    let map = rec_json["p"].as_object().ok_or("missing p in RECIP")?;
    let mut checked = 0usize;
    for (name, entry) in map {
        let d = entry["degree"].as_u64().unwrap() as usize;
        let m = entry["m"].as_u64().unwrap() as usize;
        let n = entry["grid"].as_u64().unwrap() as usize;
        let coeff_rows = entry["coefficients"].as_array().unwrap();
        let mut coeff = Vec::with_capacity(d + 1);
        let mut co_l1 = Rat::zero();
        let mut q_mat = vec![0i64; (d + 1) * (d + 1)];
        for (i, row) in coeff_rows.iter().enumerate() {
            let mut rvec = Vec::with_capacity(d + 1);
            for (j, v) in row.as_array().unwrap().iter().enumerate() {
                let rv = parse_rat(v.as_str().unwrap())?;
                co_l1 += rv.abs();
                q_mat[i * (d + 1) + j] = floor_scaled_i64(&rv, s);
                rvec.push(rv);
            }
            coeff.push(rvec);
        }

        let n1 = (n - 1) as i64;
        let d1 = d + 1;
        let mut tp = vec![0i64; n * d1];
        let mut fm = vec![0i64; n];
        for idx in 0..n {
            let x = rat_i64(2 * (idx as i64), n1) - Rat::one();
            let mut a = vec![Rat::one(), x.clone()];
            for _ in 2..d1 {
                let len = a.len();
                let nxt = rat_i64(2, 1) * &x * &a[len - 1] - &a[len - 2];
                a.push(nxt);
            }
            for p in 0..d1 {
                tp[idx * d1 + p] = floor_scaled_i64(&a[p], s);
            }
            let h = &c + &r * &x;
            let val_rat = if m == 0 {
                Rat::one() / (rat_i64(2, 1) - rat_i64(2, 1) * &h)
            } else {
                let base = Rat::one() - &h * &h;
                let mut pow = Rat::one();
                for _ in 0..m { pow *= &base; }
                Rat::one() / pow
            };
            let qv = sqrt_floor_scaled(&val_rat, s);
            assert!(qv < 3 * s);
            fm[idx] = qv;
        }

        // tmp[i, j] = floor((sum_p tp[i, p] * q[p, j]) / s)
        let mut tmp = vec![0i64; n * d1];
        for i in 0..n {
            for j in 0..d1 {
                let mut acc: i128 = 0;
                for p in 0..d1 {
                    acc += (tp[i * d1 + p] as i128) * (q_mat[p * d1 + j] as i128);
                }
                tmp[i * d1 + j] = floor_div_i128(acc, s as i128) as i64;
            }
        }
        let max_diff: i64 = (0..n)
            .into_par_iter()
            .map(|i| {
                let mut md = 0i64;
                for j in 0..n {
                    let mut acc: i128 = 0;
                    for p in 0..d1 {
                        acc += (tmp[i * d1 + p] as i128) * (tp[j * d1 + p] as i128);
                    }
                    let v = floor_div_i128(acc, s as i128) as i64;
                    let low = floor_div_i128((fm[i] as i128) * (fm[j] as i128), s as i128) as i64;
                    let high = ceil_div_i128(((fm[i] + 1) as i128) * ((fm[j] + 1) as i128), s as i128) as i64;
                    md = md.max(high - v).max(v - low);
                }
                md
            })
            .reduce(|| 0i64, |a, b| a.max(b));

        let er = (d1 * d1) as i64
            + 2 * rat_ceil(&(&co_l1 + Rat::one())).to_i64().unwrap()
            + d1 as i64
            + 1;
        let griderr = Rat::new(BigInt::from(max_diff + er), BigInt::from(s));
        let ax = if lo.abs() > hi.abs() { lo.abs() } else { hi.abs() };
        let z = Rat::one() - &ax * &ax;
        let f2 = if m == 0 {
            let denom = rat_i64(2, 1) - rat_i64(2, 1) * &hi;
            rat_i64(3, 1) * &r * &r / (&denom * &denom * &denom)
        } else {
            let mut zpow = Rat::one();
            for _ in 0..(m + 2) { zpow *= &z; }
            Rat::from_integer(BigInt::from(m as u64))
                * &r
                * &r
                * (Rat::one() + Rat::from_integer(BigInt::from((m + 1) as u64)) * &ax * &ax)
                / zpow
        };
        let mut p2 = Rat::zero();
        for i in 0..d1 {
            for j in 0..d1 {
                let ii = i as i64;
                let jj = j as i64;
                let w = ii.pow(4) - ii * ii + jj.pow(4) - jj * jj;
                p2 += coeff[i][j].abs() * rat_i64(w, 3);
            }
        }
        let cur = rat_i64(4, 8 * n1 * n1) * (&p2 + rat_i64(2, 1) * &f2);
        let total_e = &griderr + &cur;
        let arch_e = parse_rat(entry["er"].as_str().unwrap())?;
        if total_e != arch_e {
            return Err(format!("RECIP_{k}.{name}: exact er mismatch"));
        }
        checked += 1;
    }
    println!(
        "  [PASS] degree {k} reciprocal/inv-sine 2D grid ({checked} polynomials, exact match, {:.3}s)",
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

/// 4. Independently verify CSC sparse column contraction (`PENCIL.npz` + `SOLUTION.npz`)
///    and exact energy margins for degrees 7 and 8 (`DEGREE_BOUND.json`).
pub fn verify_degree_confirm(side_dir: &Path, deg_dir: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    let m_exact = parse_rat("283449/500000")?;
    let m_f64 = rat_from_f64(0.566898f64)?;
    let two_minus_2m = rat_i64(2, 1) - rat_i64(2, 1) * &m_f64;
    // Exact sqrt floor at scale 2^100 (matches physical_map.sqfloor)
    let sq_scale: BigInt = BigInt::one() << 100;
    let sq_num = two_minus_2m.numer() * &sq_scale * &sq_scale;
    let sq_q = isqrt_bigint(&(&sq_num / two_minus_2m.denom()));
    let w_rat = Rat::new(sq_q, sq_scale);
    let inv_w = Rat::one() / &w_rat;
    let pad = Rat::new(BigInt::one(), BigInt::one() << 34);

    let deg_bound = read_json(&deg_dir.join("DEGREE_BOUND.json"))?;

    for (idx, k) in [7usize, 8usize].iter().copied().enumerate() {
        let (run_dir, audit_path) = if k == 7 {
            (
                side_dir.join("n11_side_delaunay_degree7_window_float_20261129/star/runs/R53.25_h4_K20_q2_simpwide_t2"),
                side_dir.join("n11_side_delaunay_degree7_window_float_20261129/incidence/STAR_R53.25_h4_K20_q2_simpwide_t2.json"),
            )
        } else {
            (
                side_dir.join("n11_side_delaunay_marked_cap_degree7_float_20261129/degree7/runs/R55_k8_h3_K16_strong_q2"),
                side_dir.join("n11_side_delaunay_marked_cap_degree7_float_20261129/physical/DEGREE_AUDIT.json"),
            )
        };
        let phys = read_json(&deg_dir.join(format!("PHYSICAL_{k}.json")))?;
        let core = read_json(&deg_dir.join(format!("CORE_{k}.json")))?;
        let solve = read_json(&run_dir.join("SOLVE.json"))?;
        let audit_json = read_json(&audit_path)?;
        let dg = if k == 7 {
            audit_json.clone()
        } else {
            audit_json["dual"]
                .as_array()
                .unwrap()
                .iter()
                .find(|v| v["model"].as_str() == Some("R55_k8_h3_K16_strong_q2"))
                .ok_or("missing R55 model in DEGREE_AUDIT.json")?
                .clone()
        };
        let lit_str = dg
            .get("paid_minus_decimal_U_exact_for_binary_pencil")
            .or_else(|| dg.get("paid_minus_decimal_U_exact"))
            .and_then(|v| v.as_str())
            .ok_or("missing literal margin")?;
        let lit = parse_rat(lit_str)?;

        // Check SHA-256 of SOLUTION.npz and old exact audit
        let sol_sha = sha256_file(&run_dir.join("SOLUTION.npz"))?;
        if phys["original_dual"].as_str() != Some(sol_sha.as_str()) {
            return Err(format!("degree {k}: SOLUTION.npz sha mismatch"));
        }
        let audit_sha = sha256_file(&audit_path)?;
        if phys["old_exact"].as_str() != Some(audit_sha.as_str()) {
            return Err(format!("degree {k}: old_exact sha mismatch"));
        }

        // Partition check: explicit ⊔ dropped == all block_names
        let core_rec = core["rec"].as_object().unwrap();
        let mut explicit: HashSet<String> = core_rec.keys().cloned().collect();
        explicit.insert(if k == 7 { "cartesian_face_azimuth_4_False".into() } else { "cyclic_arc_sum".into() });
        let alltags: HashSet<String> = solve["block_names"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap().to_string())
            .collect();
        let dropped: HashSet<String> = phys["secondary_per_block_standalone_upper"]
            .as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect();
        if !explicit.is_disjoint(&dropped) || explicit.len() + dropped.len() != alltags.len() {
            return Err(format!("degree {k}: block partition mismatch"));
        }
        assert_eq!(phys["stationarity"].as_bool(), Some(false));

        // Verify core_debit exact sum
        let mut core_sum = Rat::zero();
        for b in core_rec.values() {
            core_sum += parse_rat(b["original_dual_debit"].as_str().unwrap())?;
        }
        assert_eq!(core_sum, parse_rat(phys["core_debit"].as_str().unwrap())?);

        // Load PENCIL.npz (CSC) and SOLUTION.npz purely in Rust
        let pencil = CscMatrix::load_scipy_npz(&run_dir.join("PENCIL.npz"))?;
        let sol_map = load_npz(&run_dir.join("SOLUTION.npz"))?;
        let dual_f64 = sol_map.get("dual").ok_or("missing dual")?.as_f64()?;
        let lims_f64 = sol_map.get("limits").ok_or("missing limits")?.as_f64()?;

        let z_rats: Vec<Rat> = dual_f64.iter().map(|&x| rat_from_f64(x)).collect::<Result<_, _>>()?;
        let lim_rats: Vec<Rat> = lims_f64.iter().map(|&x| rat_from_f64(x)).collect::<Result<_, _>>()?;

        // Check limits >= 1 and min(>1) + pad > 1/w
        let mut min_gt1: Option<Rat> = None;
        for l in &lim_rats {
            assert!(*l >= Rat::one());
            if *l > Rat::one() {
                min_gt1 = Some(match min_gt1 {
                    None => l.clone(),
                    Some(cur) => cur.min(l.clone()),
                });
            }
        }
        assert!(min_gt1.unwrap() + &pad > inv_w);

        let zd = z_rats.iter().map(|r| r.denom().clone()).max().unwrap_or_else(BigInt::one);
        let mut zz: Vec<BigInt> = Vec::with_capacity(pencil.nrows);
        let block_names = solve["block_names"].as_array().unwrap();
        let blocks = solve["blocks"].as_array().unwrap();
        let mut off = 0usize;
        for (lbl_v, h_v) in block_names.iter().zip(blocks.iter()) {
            let lbl = lbl_v.as_str().unwrap();
            let h = h_v.as_i64().unwrap();
            let n = if h > 0 { (h * (h + 1) / 2) as usize } else { (-h) as usize };
            let is_dropped = dropped.contains(lbl);
            for r in &z_rats[off..off + n] {
                if is_dropped {
                    let scaled = r * Rat::from_integer(zd.clone());
                    assert!(scaled.denom().is_one());
                    zz.push(scaled.numer().clone());
                } else {
                    zz.push(BigInt::zero());
                }
            }
            off += n;
        }
        assert_eq!(off, pencil.nrows);
        assert_eq!(off, phys["packed_rows"].as_u64().unwrap() as usize);

        // Find max denominator among PENCIL.data (all powers of 2)
        let mut md = BigInt::one();
        let mut data_ratios = Vec::with_capacity(pencil.data.len());
        for &val in &pencil.data {
            let (p, q) = f64_as_integer_ratio(val)?;
            if q > md { md = q.clone(); }
            data_ratios.push((p, q));
        }
        let denom_prod = &zd * &md;

        // Exact CSC column contraction (parallelized across columns with rayon)
        let vec_rats: Vec<Rat> = (0..pencil.ncols)
            .into_par_iter()
            .map(|col| {
                let mut acc = BigInt::zero();
                for p_idx in pencil.col_ptr[col]..pencil.col_ptr[col + 1] {
                    let g = &zz[pencil.row_idx[p_idx]];
                    if !bigint_is_zero(g) {
                        let (ref num, ref den) = data_ratios[p_idx];
                        acc += (&md / den) * num * g;
                    }
                }
                Rat::new(acc, denom_prod.clone())
            })
            .collect();

        let mut loss_sum = -vec_rats[0].clone();
        for (v, l) in vec_rats[1..].iter().zip(lim_rats.iter()) {
            let bound = if *l == Rat::one() { l.clone() } else { l + &pad };
            loss_sum += v.abs() * bound;
        }
        let loss = if loss_sum.is_positive() { loss_sum } else { Rat::zero() };
        let arch_sec_debit = parse_rat(phys["all_secondary_rows_debit"].as_str().unwrap())?;
        assert!(loss >= arch_sec_debit);

        let costs = parse_rat(phys["core_debit"].as_str().unwrap())?
            + parse_rat(phys["angular_rows_debit"].as_str().unwrap())?
            + parse_rat(phys["additional_residual_debit"].as_str().unwrap())?;
        let main_margin = &lit - &costs - &arch_sec_debit;
        let alt_margin = &lit - &costs - &loss;
        assert_eq!(main_margin, parse_rat(phys["original_energy_margin"].as_str().unwrap())?);
        assert!(alt_margin.is_positive());

        let db_entry = &deg_bound["energy_cases"][idx];
        assert_eq!(parse_rat(db_entry["independent_dropped_debit"].as_str().unwrap())?, loss);
        assert_eq!(
            parse_rat(db_entry["independent_with_common_reciprocal_box"].as_str().unwrap())?,
            alt_margin
        );
        println!(
            "  [PASS] degree {k} CSC column contraction ({}x{}, nnz={}, alt_margin={:.8}, exact match)",
            pencil.nrows,
            pencil.ncols,
            pencil.data.len(),
            rat_to_f64_approx(&alt_margin)
        );
    }

    // Verify SHA-256 manifest in DEGREE_BOUND.json
    let sha_map = deg_bound["sha"].as_object().unwrap();
    for (fname, expected) in sha_map {
        if fname.starts_with("prior_") {
            continue;
        }
        let actual = sha256_file(&deg_dir.join(fname))?;
        if actual != expected.as_str().unwrap() {
            return Err(format!("DEGREE_BOUND sha mismatch for {fname}"));
        }
    }
    assert_eq!(parse_rat(deg_bound["local_premises"]["pair_cap"].as_str().unwrap())?, m_exact);
    println!(
        "  [PASS] DEGREE_BOUND.json SHA-256 manifest verified ({:.3}s)",
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

pub fn run_all(side_dir: &Path) -> Result<(), String> {
    println!("=== [1/3] Verifying degree7_only/ (Degrees 7, 8, 9, 10) ===");
    let deg_dir = side_dir.join("n11_main_root074_ancestors_exact_20261203/degree7_only");
    verify_high_degrees(&deg_dir)?;
    verify_angle_grid(side_dir, &deg_dir, 7)?;
    verify_angle_grid(side_dir, &deg_dir, 8)?;
    verify_reciprocal(&deg_dir, 7)?;
    verify_reciprocal(&deg_dir, 8)?;
    verify_degree_confirm(side_dir, &deg_dir)?;
    Ok(())
}
