mod angle_boxes;
mod caps_ceilings;
mod degree;
mod graphs_all;
mod npy;
mod rational;
mod root_bands;

use std::env;
use std::path::PathBuf;
use std::process;
use std::time::Instant;

fn main() {
    let raw_args: Vec<String> = env::args().skip(1).collect();
    if let Some(flag) = raw_args.iter().find(|a| a.starts_with("--")) {
        eprintln!("VERIFICATION FAILED: unknown flag '{flag}' (use: all | stage2 | degree | caps | bands | graphs [side_experiments_dir])");
        process::exit(1);
    }

    let mode = raw_args.first().map(|s| s.as_str()).unwrap_or("all");
    let side_dir = raw_args
        .get(1)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("data/side_experiments"));

    let t0 = Instant::now();
    println!("thomson_n11_verifier v1.0.0 — Pure-Rust structural, partition, Q=2^72 tree, grid & SHA-256 verifier");
    println!("side_experiments root: {}", side_dir.display());

    let res = match mode {
        "degree" => degree::run_all(&side_dir),
        "caps" => caps_ceilings::run_all(&side_dir),
        "bands" => root_bands::run_all(&side_dir),
        "graphs" => graphs_all::run_all(&side_dir),
        "stage2" => root_bands::run_all(&side_dir).and_then(|_| graphs_all::run_all(&side_dir)),
        "all" => degree::run_all(&side_dir)
            .and_then(|_| caps_ceilings::run_all(&side_dir))
            .and_then(|_| root_bands::run_all(&side_dir))
            .and_then(|_| graphs_all::run_all(&side_dir)),
        other => Err(format!(
            "unknown mode '{other}'; use: all | stage2 | degree | caps | bands | graphs"
        )),
    };

    match res {
        Ok(()) => {
            println!("\nALL REQUESTED CHECKS PASSED in {:.3}s", t0.elapsed().as_secs_f64());
        }
        Err(e) => {
            eprintln!("\nVERIFICATION FAILED: {e}");
            process::exit(1);
        }
    }
}
