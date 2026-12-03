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
    ensures accepted == (installer@ == "1aa6e108fb86d03a5b4decfbfe0c5a0f510fbb7e9ca1aa12fb6e3b404925c23a"@
        && manifest@ == "a6f4093d49debee3a1c4694e2a05963b4a43df90769cab95e7b431b5f9d28f10"@),
{
    *installer == "1aa6e108fb86d03a5b4decfbfe0c5a0f510fbb7e9ca1aa12fb6e3b404925c23a".to_string()
        && *manifest == "a6f4093d49debee3a1c4694e2a05963b4a43df90769cab95e7b431b5f9d28f10".to_string()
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
