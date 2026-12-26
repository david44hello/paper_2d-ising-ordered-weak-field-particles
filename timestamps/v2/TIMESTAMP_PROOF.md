# Cryptographic Timestamp Proof — paper_2d-ising-ordered-weak-field-particles (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_2d-ising-ordered-weak-field-particles (v2)`
- **Proof Package Generated:** `2026-12-26 13:52:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `50fc500052d488b4692caec52d2770627a0b236969ff947114b4009bd879b30e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 13:52:13 UTC** (signed by DigiCert, serial `0x424B1294F0C8F3363CE02602DE48CFE1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 13:52 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `ising_2d_ordered_weak_field_particles_v2.pdf` | 569,231 | `87ebb0226b815a026cdeded91ae172e04380dfff0e0835e453ebf110595ceb34` |
| `ising_2d_ordered_weak_field_particles_v2.tex` | 83,674 | `ff54a6916a24b2df8044e4bb125efec5eff3dcb8a915e4f9856208dfde34fb43` |
| `ising_2d_ordered_weak_field_particles_v2_source.zip` | 27,766 | `d162d72e38674fad0fa35db44de8ceb5643e4fbd36e7411f58013ad84ea7e3ad` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `50fc500052d488b4692caec52d2770627a0b236969ff947114b4009bd879b30e`) at **`2026-12-26 13:52:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `ising_2d_ordered_weak_field_particles_v2.pdf.tsr` certifies `ising_2d_ordered_weak_field_particles_v2.pdf` (SHA-256 `87ebb0226b815a026cdeded91ae172e04380dfff0e0835e453ebf110595ceb34`) at **`2026-12-26 13:52:13 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `50fc500052d488b4692caec52d2770627a0b236969ff947114b4009bd879b30e`) — **Pending Bitcoin confirmation — submitted 2026-12-26 13:52 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `ising_2d_ordered_weak_field_particles_v2.pdf.ots` certifies `ising_2d_ordered_weak_field_particles_v2.pdf` (SHA-256 `87ebb0226b815a026cdeded91ae172e04380dfff0e0835e453ebf110595ceb34`) — **Pending Bitcoin confirmation — submitted 2026-12-26 13:52 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25656829
- **GitHub:** https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25656829`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_2d-ising-ordered-weak-field-particles (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `ising_2d_ordered_weak_field_particles_v2.pdf` and `ising_2d_ordered_weak_field_particles_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
