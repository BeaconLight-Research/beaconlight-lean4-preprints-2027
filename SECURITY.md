# Security & Verification Integrity Policy

BeaconLight Research publishes machine-checked Lean 4 formalizations, zero-float exact verification scripts, and reproducible archival bundles. We treat mathematical integrity, cryptographic checksum reproducibility, and script execution safety as first-class security properties.

## Supported Scope

This policy applies to all public verification scripts, Lean 4 proof sources, SHA-256 manifests, and reproducible preprint bundles in `BeaconLight-Research/beaconlight-lean4-preprints-2027` and sibling BeaconLight Research public repositories.

## Reporting a Vulnerability or Integrity Issue

If you discover:
- A security vulnerability in any verification script, build harness, or dependency configuration;
- A `sorry`, non-standard axiom, or soundness flaw in a Lean 4 formalization; or
- A SHA-256 digest mismatch, tampered release artifact, or provenance discrepancy against a published Zenodo DOI,

please report it privately to:

- **Email:** `security@garmanunifiedsystems.com`
- **RFC 9116 Security Contact:** `https://beaconlightresearch.org/.well-known/security.txt`
- **Preferred Languages:** English (`en`)

Please include the affected repository path, commit SHA or Zenodo DOI, minimal reproduction steps, and the output of your local verifier or `lake build` run.

## Response & Disclosure Timeline

- **Initial Acknowledgement:** Within 48 hours of receipt.
- **Triage & Verification:** Within 5 business days, with an independent re-check of the reported script or Lean 4 kernel output.
- **Remediation & Public Notice:** Confirmed security or soundness defects are patched promptly and documented via a signed commit and updated Zenodo erratum/versioned DOI.

## Safe Harbor

Good-faith security research, independent formal-proof auditing, and responsible disclosure conducted against public repositories without disrupting infrastructure are welcomed and authorized.
