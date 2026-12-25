# Cryptographic Timestamp Proof — paper_2d-ising-ordered-weak-field-particles (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_2d-ising-ordered-weak-field-particles (v1)`
- **Proof Package Generated:** `2026-12-25 13:20:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f7f5412cefa9e3fcbacd387b7fc9ef9b79e0fdc405906468af18d0d31a5d6821`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 13:20:20 UTC** (signed by DigiCert, serial `0xA07F9610C73A042055D3DF75A9FEAC5F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 13:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `ising_2d_ordered_weak_field_particles_v1.pdf` | 544,797 | `89f171f62115f7152552c74be2ea2b202ed2e162476b872b3a530908136320b4` |
| `ising_2d_ordered_weak_field_particles_v1.tex` | 83,291 | `4d5805f327edbe42747508b43c51940675bba995cb86e8ccc2c889acd6cf1629` |
| `ising_2d_ordered_weak_field_particles_v1_source.zip` | 27,695 | `c6e52fdb3185444aa1e4b3e1950605e97c7864dfe159d5f7fb15e658f18e3c7b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f7f5412cefa9e3fcbacd387b7fc9ef9b79e0fdc405906468af18d0d31a5d6821`) at **`2026-12-25 13:20:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `ising_2d_ordered_weak_field_particles_v1.pdf.tsr` certifies `ising_2d_ordered_weak_field_particles_v1.pdf` (SHA-256 `89f171f62115f7152552c74be2ea2b202ed2e162476b872b3a530908136320b4`) at **`2026-12-25 13:20:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f7f5412cefa9e3fcbacd387b7fc9ef9b79e0fdc405906468af18d0d31a5d6821`) — **Pending Bitcoin confirmation — submitted 2026-12-25 13:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `ising_2d_ordered_weak_field_particles_v1.pdf.ots` certifies `ising_2d_ordered_weak_field_particles_v1.pdf` (SHA-256 `89f171f62115f7152552c74be2ea2b202ed2e162476b872b3a530908136320b4`) — **Pending Bitcoin confirmation — submitted 2026-12-25 13:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25630120
- **GitHub:** https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25630120`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_2d-ising-ordered-weak-field-particles (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `ising_2d_ordered_weak_field_particles_v1.pdf` and `ising_2d_ordered_weak_field_particles_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
