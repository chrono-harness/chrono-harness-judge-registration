//! The Runner checks execute the installer reviewed for this host.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
fn deployed_installer() -> &'static str {
    include_str!("../../../.chrono-harness/ci/install.sh")
}

fn accepts_installer(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "dde83b4b520668ab4dc0ef53862f56a91410f66ab60457ef9a76aaf42c466a7d"@),
{
    *digest == "dde83b4b520668ab4dc0ef53862f56a91410f66ab60457ef9a76aaf42c466a7d".to_string()
}
fn deployed_setup() -> (&'static str, &'static str) {
    (
        include_str!("../../../.chrono-harness/install-tools.sh"),
        include_str!("../../../.config/mise/conf.d/chrono-harness.toml"),
    )
}

fn accepts_setup(installer: &String, manifest: &String) -> (accepted: bool)
    ensures accepted == (installer@ == "6b23ad733be061151538a798edde81bcfff0ab9e180fe53b3d3cd981906734ae"@
        && manifest@ == "6b50e47cf01b5e76cf17b2f0dbc900c9be745a7a104e262a7f681a5696d7a209"@),
{
    *installer == "6b23ad733be061151538a798edde81bcfff0ab9e180fe53b3d3cd981906734ae".to_string()
        && *manifest == "6b50e47cf01b5e76cf17b2f0dbc900c9be745a7a104e262a7f681a5696d7a209".to_string()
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
