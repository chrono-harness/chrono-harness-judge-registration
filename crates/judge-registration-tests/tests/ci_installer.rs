//! The Runner checks execute the installer reviewed for this host.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
fn deployed_installer() -> &'static str {
    include_str!("../../../.chrono-harness/ci/install.sh")
}

fn accepts_installer(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "6101f9390622d8bcb801dad120498b91f584fb5d999105aec47bdb072a2aea79"@),
{
    *digest == "6101f9390622d8bcb801dad120498b91f584fb5d999105aec47bdb072a2aea79".to_string()
}
fn deployed_setup() -> (&'static str, &'static str) {
    (
        include_str!("../../../.chrono-harness/install-tools.sh"),
        include_str!("../../../.config/mise/conf.d/chrono-harness.toml"),
    )
}

fn accepts_setup(installer: &String, manifest: &String) -> (accepted: bool)
    ensures accepted == (installer@ == "6b3c858f5a1df49a1a0cd9adf7366cc9c99118344887595591ac7059a6724156"@
        && manifest@ == "5142d25297bb114300c3175b43b4fcdad3f634b236911a5255130517fc9033a8"@),
{
    *installer == "6b3c858f5a1df49a1a0cd9adf7366cc9c99118344887595591ac7059a6724156".to_string()
        && *manifest == "5142d25297bb114300c3175b43b4fcdad3f634b236911a5255130517fc9033a8".to_string()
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

#[cfg(not(verus_keep_ghost))]
#[test]
fn checked_setup_matches_the_deployed_installer_and_manifest() {
    use sha2::{Digest, Sha256};

    let (installer, manifest) = deployed_setup();
    let digest = |source: &str| {
        Sha256::digest(source.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>()
    };
    let installer_digest = digest(installer);
    let manifest_digest = digest(manifest);
    let different = digest("");
    assert!(accepts_setup(&installer_digest, &manifest_digest));
    assert!(!accepts_setup(&different, &manifest_digest));
    assert!(!accepts_setup(&installer_digest, &different));
}
