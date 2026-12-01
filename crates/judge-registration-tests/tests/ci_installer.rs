//! The Runner checks execute the installer reviewed for this host.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
fn deployed_installer() -> &'static str {
    include_str!("../../../.chrono-harness/ci/install.sh")
}

fn accepts_installer(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "3166c76a9be733975cadc38c62c11f69811be3a3bbe9b11dbb4bae55826b3dbd"@),
{
    *digest == "3166c76a9be733975cadc38c62c11f69811be3a3bbe9b11dbb4bae55826b3dbd".to_string()
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checked_installer_is_the_deployed_installer() {
    use sha2::{Digest, Sha256};
    let digest = Sha256::digest(deployed_installer().as_bytes())
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect::<String>();
    assert!(accepts_installer(&digest));
}
