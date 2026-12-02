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
fn deployed_setup() -> (&'static str, &'static str) {
    (
        include_str!("../../../.chrono-harness/install-tools.sh"),
        include_str!("../../../.config/mise/conf.d/chrono-harness.toml"),
    )
}

fn accepts_setup(installer: &String, manifest: &String) -> (accepted: bool)
    ensures accepted == (installer@ == "e88d4e55d8a2e37d7b3a09b9b47e84cc7d4c70eadd42c75bc650da87d953f6da"@
        && manifest@ == "2f7d8f7fde5718305fb253af24658a152553a8d84764c15f1d02c4e2cf85c1af"@),
{
    *installer == "e88d4e55d8a2e37d7b3a09b9b47e84cc7d4c70eadd42c75bc650da87d953f6da".to_string()
        && *manifest == "2f7d8f7fde5718305fb253af24658a152553a8d84764c15f1d02c4e2cf85c1af".to_string()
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
