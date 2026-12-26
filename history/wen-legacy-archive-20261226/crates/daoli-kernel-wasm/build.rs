use std::env;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    if env::var("TARGET").as_deref() == Ok("wasm32-unknown-unknown")
        && env::var("PROFILE").as_deref() == Ok("release")
    {
        // The stripped final module can use compact LEB128 relocation operands.
        println!("cargo:rustc-link-arg-cdylib=--compress-relocations");
    }
}
