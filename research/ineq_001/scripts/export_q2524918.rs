use std::fs;

fn main() {
    let claim_s = fs::read_to_string("D:/科研验证手段/dmvk/research/ineq_001/certificates/q2524918_claim.txt").unwrap();
    let cert_s = fs::read_to_string("D:/科研验证手段/dmvk/research/ineq_001/certificates/q2524918_psatz_clean.json").unwrap();
    let parsed = dmvk::parser::parse(claim_s.trim()).unwrap();
    let (prob, cert) = dmvk::psatz::check_for_claim(&parsed.claim, &cert_s).unwrap();
    let src = dmvk::psatz::to_lean_source(&parsed.claim, &prob, &cert).unwrap();
    let outdir = "D:/dmvktools/q2524918_proof";
    fs::create_dir_all(outdir).unwrap();
    // module name file for import: Q2524918Poly.lean -> theorem dmvk_psatz is at root namespace
    fs::write(format!("{}/Q2524918Poly.lean", outdir), &src).unwrap();
    fs::create_dir_all("D:/科研验证手段/dmvk/research/ineq_001/lean").unwrap();
    fs::write("D:/科研验证手段/dmvk/research/ineq_001/lean/Q2524918Poly.lean", &src).unwrap();
    let ml = dmvk::lean::mathlib_path().unwrap();
    fs::write(format!("{}/lean_path.txt", outdir), &ml).unwrap();
    let (names, nonneg, eqs, target) = dmvk::psatz::describe_lean_parts(&prob);
    println!("names={:?}", names);
    println!("nonneg={:?}", nonneg);
    println!("eqs={:?}", eqs);
    println!("target={}", target);
    println!("src_len={}", src.len());
}
