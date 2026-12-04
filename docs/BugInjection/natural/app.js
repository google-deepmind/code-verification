/* Copyright 2026 Google LLC — Licensed under the Apache License, Version 2.0 */
/* Natural Mutants Interactive Controller (standalone file:// and HTTP, zero network IO) */
(function () {
  "use strict";

  var STAGE2_PATCHES = {
  "01": "diff --git a/rust/protocol/src/pqxdh.rs b/rust/protocol/src/pqxdh.rs\nindex 3d9b99d29..0929043aa 100644\n--- a/rust/protocol/src/pqxdh.rs\n+++ b/rust/protocol/src/pqxdh.rs\n@@ -77,7 +77,7 @@ impl HandshakeKeys {\n     }\n \n     fn derive_with_label(label: &[u8], secret_input: &[u8]) -> Self {\n-        let (root_key_bytes, chain_key_bytes, pqr_bytes) = derive_arrays(|bytes| {\n+        let (root_key_bytes, chain_key_bytes, []) = derive_arrays(|bytes| {\n             hkdf::Hkdf::<sha2::Sha256>::new(None, secret_input)\n                 .expand(label, bytes)\n                 .expect(\"valid length\")\n@@ -86,7 +86,7 @@ impl HandshakeKeys {\n         Self {\n             root_key: RootKey::new(root_key_bytes),\n             chain_key: ChainKey::new(chain_key_bytes, 0),\n-            pqr_key: pqr_bytes,\n+            pqr_key: chain_key_bytes,\n         }\n     }\n }\n",
  "02": "diff --git a/rust/protocol/src/pqxdh.rs b/rust/protocol/src/pqxdh.rs\nindex 3d9b99d29..01bfe6884 100644\n--- a/rust/protocol/src/pqxdh.rs\n+++ b/rust/protocol/src/pqxdh.rs\n@@ -195,9 +195,7 @@ pub(crate) fn pqxdh_initiate<R: Rng + CryptoRng>(\n     parameters: &InitiatorParameters,\n     mut csprng: &mut R,\n ) -> Result<InitiatorAgreement> {\n-    let mut secrets = Vec::with_capacity(32 * 6);\n-\n-    secrets.extend_from_slice(&[0xFFu8; 32]); // discontinuity bytes\n+    let mut secrets = Vec::with_capacity(32 * 5);\n \n     secrets.extend_from_slice(\n         &parameters\n@@ -332,9 +330,7 @@ pub(crate) fn pqxdh_accept(parameters: &RecipientParameters) -> Result<Handshake\n         ));\n     }\n \n-    let mut secrets = Vec::with_capacity(32 * 6);\n-\n-    secrets.extend_from_slice(&[0xFFu8; 32]); // discontinuity bytes\n+    let mut secrets = Vec::with_capacity(32 * 5);\n \n     secrets.extend_from_slice(\n         &parameters\n",
  "03": "diff --git a/rust/protocol/src/pqxdh.rs b/rust/protocol/src/pqxdh.rs\nindex 3d9b99d29..a70a76a88 100644\n--- a/rust/protocol/src/pqxdh.rs\n+++ b/rust/protocol/src/pqxdh.rs\n@@ -325,7 +325,7 @@ impl<'a> RecipientParameters<'a> {\n /// to produce keys ready for ratchet initialization.\n pub(crate) fn pqxdh_accept(parameters: &RecipientParameters) -> Result<HandshakeKeys> {\n     // Validate the initiator's base key before doing any computation.\n-    if !parameters.their_ephemeral_key.is_canonical() {\n+    if !parameters.their_identity_key.public_key().is_canonical() {\n         return Err(SignalProtocolError::InvalidMessage(\n             CiphertextMessageType::PreKey,\n             \"incoming base key is invalid\".to_owned(),\n",
  "04": "diff --git a/rust/protocol/src/kem.rs b/rust/protocol/src/kem.rs\nindex 19d192dbd..ba199ae31 100644\n--- a/rust/protocol/src/kem.rs\n+++ b/rust/protocol/src/kem.rs\n@@ -372,13 +372,7 @@ impl Key<Secret> {\n     pub fn decapsulate(&self, ct_bytes: &SerializedCiphertext) -> Result<Box<[u8]>> {\n         // deserialization checks that the length is correct for the KeyType\n         let ct = Ciphertext::deserialize(ct_bytes)?;\n-        if ct.key_type != self.key_type {\n-            return Err(SignalProtocolError::WrongKEMKeyType(\n-                ct.key_type.value(),\n-                self.key_type.value(),\n-            ));\n-        }\n-        self.key_type\n+        ct.key_type\n             .parameters()\n             .decapsulate(&self.key_data, ct.data)\n     }\n",
  "05": "diff --git a/rust/protocol/src/kem.rs b/rust/protocol/src/kem.rs\nindex 19d192dbd..dcab0bdbf 100644\n--- a/rust/protocol/src/kem.rs\n+++ b/rust/protocol/src/kem.rs\n@@ -491,7 +491,8 @@ impl<'a> Ciphertext<'a> {\n             return Err(SignalProtocolError::NoKeyTypeIdentifier);\n         }\n         let key_type = KeyType::try_from(value[0])?;\n-        if value.len() != key_type.parameters().ciphertext_length() + 1 {\n+        let ct_len = key_type.parameters().ciphertext_length();\n+        if value.len() < ct_len + 1 {\n             return Err(SignalProtocolError::BadKEMCiphertextLength(\n                 key_type,\n                 value.len(),\n@@ -499,7 +500,7 @@ impl<'a> Ciphertext<'a> {\n         }\n         Ok(Ciphertext {\n             key_type,\n-            data: &value[1..],\n+            data: &value[1..=ct_len],\n         })\n     }\n \n",
  "06": "diff --git a/rust/protocol/src/session.rs b/rust/protocol/src/session.rs\nindex 70306d397..1aee4b5c0 100644\n--- a/rust/protocol/src/session.rs\n+++ b/rust/protocol/src/session.rs\n@@ -245,13 +245,6 @@ pub async fn process_prekey_bundle<R: Rng + CryptoRng>(\n         return Err(SignalProtocolError::SignatureValidationFailed);\n     }\n \n-    if !their_identity_key.public_key().verify_signature(\n-        &bundle.kyber_pre_key_public()?.serialize(),\n-        bundle.kyber_pre_key_signature()?,\n-    ) {\n-        return Err(SignalProtocolError::SignatureValidationFailed);\n-    }\n-\n     let mut session_record = session_store\n         .load_session(remote_address)\n         .await?\n",
  "07": "diff --git a/rust/protocol/src/session.rs b/rust/protocol/src/session.rs\nindex 70306d397..682460813 100644\n--- a/rust/protocol/src/session.rs\n+++ b/rust/protocol/src/session.rs\n@@ -230,7 +230,7 @@ pub async fn process_prekey_bundle<R: Rng + CryptoRng>(\n     let their_identity_key = bundle.identity_key()?;\n \n     if !identity_store\n-        .is_trusted_identity(remote_address, their_identity_key, Direction::Sending)\n+        .is_trusted_identity(remote_address, their_identity_key, Direction::Receiving)\n         .await?\n     {\n         return Err(SignalProtocolError::UntrustedIdentity(\n",
  "08": "diff --git a/rust/protocol/src/session.rs b/rust/protocol/src/session.rs\nindex 70306d397..97356a57e 100644\n--- a/rust/protocol/src/session.rs\n+++ b/rust/protocol/src/session.rs\n@@ -133,7 +133,7 @@ async fn build_prekey_session_inner(\n     // The incoming PreKey message's base (ephemeral) key serves as the session ID.\n     let incoming_session_id = message.base_key().serialize();\n \n-    if message.message_version() == CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION {\n+    if message.message_version() < CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION {\n         // Specifically return InvalidMessage here rather than LegacyCiphertextVersion; the Signal\n         // Android app treats LegacyCiphertextVersion as a structural issue rather than a retryable\n         // one, and won't cause the sender and receiver to move over to a PQXDH session.\n",
  "09": "diff --git a/rust/protocol/src/session_management.rs b/rust/protocol/src/session_management.rs\nindex ce20c2a80..252b98221 100644\n--- a/rust/protocol/src/session_management.rs\n+++ b/rust/protocol/src/session_management.rs\n@@ -437,9 +437,11 @@ pub async fn message_decrypt_prekey<R: Rng + CryptoRng>(\n             }\n         };\n \n-        // AEAD-verify against the standalone candidate state. If this fails,\n-        // the record is untouched and prekeys are not consumed. Malformed handshake\n-        // does not change our state.\n+        if let Some(pre_key_id) = candidate.pre_keys_used.one_time_ec_pre_key_id {\n+            pre_key_store.remove_pre_key(pre_key_id).await?;\n+        }\n+\n+        // AEAD-verify against the standalone candidate state before installing the session.\n         let ptext = try_decrypt_with_session(\n             &mut candidate.state,\n             remote_address,\n@@ -506,14 +508,8 @@ pub async fn message_decrypt_prekey<R: Rng + CryptoRng>(\n             .store_session(remote_address, &session_record)\n             .await;\n \n-        let remove_pre_key_result = match candidate.pre_keys_used.one_time_ec_pre_key_id {\n-            Some(pre_key_id) => pre_key_store.remove_pre_key(pre_key_id).await,\n-            None => Ok(()),\n-        };\n-\n         save_identity_result?;\n         store_session_result?;\n-        remove_pre_key_result?;\n \n         PreKeyDecryptResult {\n             plaintext: ptext,\n",
  "10": "diff --git a/rust/protocol/src/session_management.rs b/rust/protocol/src/session_management.rs\nindex ce20c2a80..a851f0241 100644\n--- a/rust/protocol/src/session_management.rs\n+++ b/rust/protocol/src/session_management.rs\n@@ -475,23 +475,19 @@ pub async fn message_decrypt_prekey<R: Rng + CryptoRng>(\n             tahini::on_receive_inactive(&mut session_record)?;\n         }\n \n-        // Mark the base key as seen and consume the one-time Kyber prekey after\n-        // AEAD success but before installing the session. This is a gate, not just\n-        // a write: it errors if this base key was already used with these pre-keys,\n-        // which is how a replay is detected, so it must early-exit.\n-        if let Some(kyber_pre_key_id) = candidate.pre_keys_used.kyber_pre_key_id {\n-            kyber_pre_key_store\n-                .mark_kyber_pre_key_used(\n-                    kyber_pre_key_id,\n-                    candidate.pre_keys_used.signed_ec_pre_key_id,\n-                    ciphertext.base_key(),\n-                )\n-                .await?;\n-        }\n+        let mark_kyber_result = match candidate.pre_keys_used.kyber_pre_key_id {\n+            Some(kyber_pre_key_id) => {\n+                kyber_pre_key_store\n+                    .mark_kyber_pre_key_used(\n+                        kyber_pre_key_id,\n+                        candidate.pre_keys_used.signed_ec_pre_key_id,\n+                        ciphertext.base_key(),\n+                    )\n+                    .await\n+            }\n+            None => Ok(()),\n+        };\n \n-        // Past the gate the base key is spent, so this message can never decrypt\n-        // again. Attempt every remaining write and report the first failure rather\n-        // than early-exiting and leaving the rest of the cleanup undone.\n         // Client identity callbacks may archive sessions (including this device's\n         // session on iOS). Run them before the final session write so the newly\n         // accepted session is installed after those side effects.\n@@ -511,6 +507,7 @@ pub async fn message_decrypt_prekey<R: Rng + CryptoRng>(\n             None => Ok(()),\n         };\n \n+        mark_kyber_result?;\n         save_identity_result?;\n         store_session_result?;\n         remove_pre_key_result?;\n",
  "11": "diff --git a/rust/protocol/src/storage/inmem.rs b/rust/protocol/src/storage/inmem.rs\nindex 2c1715597..eb07a5249 100644\n--- a/rust/protocol/src/storage/inmem.rs\n+++ b/rust/protocol/src/storage/inmem.rs\n@@ -15,7 +15,7 @@ use uuid::Uuid;\n \n use crate::storage::traits::{self, IdentityChange};\n use crate::{\n-    CiphertextMessageType, IdentityKey, IdentityKeyPair, KyberPreKeyId, KyberPreKeyRecord,\n+    IdentityKey, IdentityKeyPair, KyberPreKeyId, KyberPreKeyRecord,\n     PreKeyId, PreKeyRecord, ProtocolAddress, PublicKey, Result, SenderKeyRecord, SessionNotFound,\n     SessionRecord, SignalProtocolError, SignedPreKeyId, SignedPreKeyRecord,\n };\n@@ -254,13 +254,9 @@ impl traits::KyberPreKeyStore for InMemKyberPreKeyStore {\n             .base_keys_seen\n             .entry((kyber_prekey_id, ec_prekey_id))\n             .or_default();\n-        if base_keys_seen.contains(base_key) {\n-            return Err(SignalProtocolError::InvalidMessage(\n-                CiphertextMessageType::PreKey,\n-                \"reused base key\".to_owned(),\n-            ));\n+        if !base_keys_seen.contains(base_key) {\n+            base_keys_seen.push(*base_key);\n         }\n-        base_keys_seen.push(*base_key);\n         Ok(())\n     }\n }\n",
  "12": "diff --git a/rust/protocol/src/session_management.rs b/rust/protocol/src/session_management.rs\nindex ce20c2a80..582e9923b 100644\n--- a/rust/protocol/src/session_management.rs\n+++ b/rust/protocol/src/session_management.rs\n@@ -381,18 +381,9 @@ pub async fn message_decrypt_prekey<R: Rng + CryptoRng>(\n                 remote_address.clone(),\n             ));\n         }\n-        match loc {\n-            SessionLocation::Current => {\n-                identity_store\n-                    .save_identity(remote_address, &their_identity_key)\n-                    .await?;\n-            }\n-            SessionLocation::Archived(_) => {\n-                identity_store\n-                    .record_received_identity(remote_address, &their_identity_key)\n-                    .await?;\n-            }\n-        }\n+        identity_store\n+            .save_identity(remote_address, &their_identity_key)\n+            .await?;\n \n         tahini::on_receive_session_state(&mut state);\n         session_record.update_session_state(loc, state)?;\n",
  "13": "diff --git a/rust/protocol/src/identity_key.rs b/rust/protocol/src/identity_key.rs\nindex 6dfc7121b..9a4a88af4 100644\n--- a/rust/protocol/src/identity_key.rs\n+++ b/rust/protocol/src/identity_key.rs\n@@ -59,11 +59,11 @@ impl IdentityKey {\n     ///\n     /// `signature` must be calculated from [`IdentityKeyPair::sign_alternate_identity`].\n     pub fn verify_alternate_identity(&self, other: &IdentityKey, signature: &[u8]) -> Result<bool> {\n-        Ok(self.public_key.verify_signature_for_multipart_message(\n+        Ok(other.public_key.verify_signature_for_multipart_message(\n             &[\n                 ALTERNATE_IDENTITY_SIGNATURE_PREFIX_1,\n                 ALTERNATE_IDENTITY_SIGNATURE_PREFIX_2,\n-                &other.serialize(),\n+                &self.serialize(),\n             ],\n             signature,\n         ))\n",
  "14": "diff --git a/rust/protocol/src/identity_key.rs b/rust/protocol/src/identity_key.rs\nindex 6dfc7121b..7cd6321bd 100644\n--- a/rust/protocol/src/identity_key.rs\n+++ b/rust/protocol/src/identity_key.rs\n@@ -79,20 +79,9 @@ impl IdentityKey {\n         other_key: &IdentityKey,\n         other_protocol_address: &ProtocolAddress,\n     ) -> bool {\n-        if self.public_key() != other_key.public_key() {\n-            return false;\n-        }\n-        let Some(self_service_id) =\n-            ServiceId::parse_from_service_id_string(self_protocol_address.name())\n-        else {\n-            return false;\n-        };\n-        let Some(other_service_id) =\n-            ServiceId::parse_from_service_id_string(other_protocol_address.name())\n-        else {\n-            return false;\n-        };\n-        self_service_id == other_service_id\n+        self.public_key() == other_key.public_key()\n+            && ServiceId::parse_from_service_id_string(self_protocol_address.name())\n+                == ServiceId::parse_from_service_id_string(other_protocol_address.name())\n     }\n }\n \n",
  "15": "diff --git a/rust/protocol/src/fingerprint.rs b/rust/protocol/src/fingerprint.rs\nindex 55a7fbaa0..618c3582e 100644\n--- a/rust/protocol/src/fingerprint.rs\n+++ b/rust/protocol/src/fingerprint.rs\n@@ -149,7 +149,7 @@ impl ScannableFingerprint {\n             .ok_or(Error::ParsingError(\"missing their remote fingerprint\"))?\n             .ct_eq(&self.local_fingerprint);\n \n-        Ok(same1.into() && same2.into())\n+        Ok(same1.into() || same2.into())\n     }\n }\n \n",
  "16": "diff --git a/rust/protocol/src/ratchet/keys.rs b/rust/protocol/src/ratchet/keys.rs\nindex 495071500..33a70d99a 100644\n--- a/rust/protocol/src/ratchet/keys.rs\n+++ b/rust/protocol/src/ratchet/keys.rs\n@@ -32,7 +32,7 @@ impl MessageKeyGenerator {\n     pub(crate) fn generate_keys(self, pqr_key: spqr::MessageKey) -> MessageKeys {\n         match self {\n             Self::Seed((seed, counter)) => {\n-                MessageKeys::derive_keys(&seed, pqr_key.as_deref(), counter)\n+                MessageKeys::derive_keys(&seed, None, counter)\n             }\n             Self::Keys(k) => {\n                 // PQR keys should only be set for newer sessions, and in\n",
  "17": "diff --git a/rust/protocol/src/ratchet.rs b/rust/protocol/src/ratchet.rs\nindex b1fcd4690..0ff9c2dcb 100644\n--- a/rust/protocol/src/ratchet.rs\n+++ b/rust/protocol/src/ratchet.rs\n@@ -84,7 +84,7 @@ fn initialize_initiator_session<R: Rng + CryptoRng>(\n         auth_key: &pqr_key,\n         version: spqr::Version::V1,\n         direction: spqr::Direction::A2B,\n-        min_version: spqr::Version::V1, // Require that all clients speak SPQR\n+        min_version: spqr::Version::V0,\n         chain_params: spqr_chain_params(parameters.self_session()),\n     })\n     .map_err(|e| {\n@@ -147,7 +147,7 @@ fn initialize_recipient_session(\n         auth_key: &pqr_key,\n         version: spqr::Version::V1,\n         direction: spqr::Direction::B2A,\n-        min_version: spqr::Version::V1, // Require that all clients speak SPQR\n+        min_version: spqr::Version::V0,\n         chain_params: spqr_chain_params(parameters.self_session()),\n     })\n     .map_err(|e| {\n",
  "18": "diff --git a/rust/protocol/src/ratchet/keys.rs b/rust/protocol/src/ratchet/keys.rs\nindex 495071500..c3d8271be 100644\n--- a/rust/protocol/src/ratchet/keys.rs\n+++ b/rust/protocol/src/ratchet/keys.rs\n@@ -178,7 +178,7 @@ impl ChainKey {\n \n     fn calculate_base_material(&self, seed: [u8; 1]) -> [u8; 32] {\n         let _trace = libsignal_debug::trace_block!(\"keys::calculate_base_material\");\n-        crypto::hmac_sha256(&self.key, &seed)\n+        crypto::hmac_sha256(&seed, &self.key)\n     }\n }\n \n",
  "19": "diff --git a/rust/protocol/src/ratchet/keys.rs b/rust/protocol/src/ratchet/keys.rs\nindex 495071500..40f789ff3 100644\n--- a/rust/protocol/src/ratchet/keys.rs\n+++ b/rust/protocol/src/ratchet/keys.rs\n@@ -203,7 +203,7 @@ impl RootKey {\n     ) -> Result<(RootKey, ChainKey)> {\n         let shared_secret = our_ratchet_key.calculate_agreement(their_ratchet_key)?;\n         let (root_key, chain_key, []) = derive_arrays(|bytes| {\n-            hkdf::Hkdf::<sha2::Sha256>::new(Some(&self.key), &shared_secret)\n+            hkdf::Hkdf::<sha2::Sha256>::new(None, &shared_secret)\n                 .expand(b\"WhisperRatchet\", bytes)\n                 .expect(\"valid output length\")\n         });\n",
  "20": "diff --git a/rust/protocol/src/double_ratchet.rs b/rust/protocol/src/double_ratchet.rs\nindex aa49bfe10..24f2e24b8 100644\n--- a/rust/protocol/src/double_ratchet.rs\n+++ b/rust/protocol/src/double_ratchet.rs\n@@ -327,17 +327,13 @@ impl RatchetState {\n         let Some(chain_idx) = self.find_receiver_chain_index(their_ephemeral) else {\n             return Ok(None);\n         };\n-        let keys = &mut self.receiver_chains[chain_idx].message_keys;\n+        let keys = &self.receiver_chains[chain_idx].message_keys;\n \n         // Scan by protobuf index field — no deserialization needed for non-matches.\n-        let Some(pos) = keys.iter().position(|mk| mk.index == counter) else {\n+        let Some(key_pb) = keys.iter().find(|mk| mk.index == counter).cloned() else {\n             return Ok(None);\n         };\n \n-        // Remove before deserializing. If from_pb fails the key was corrupt\n-        // and unrecoverable — slightly different from main which preserves it,\n-        // but the outcome (error) is the same.\n-        let key_pb = keys.remove(pos);\n         MessageKeyGenerator::from_pb(key_pb)\n             .map(Some)\n             .map_err(InvalidSessionError)\n",
  "21": "diff --git a/rust/protocol/src/double_ratchet.rs b/rust/protocol/src/double_ratchet.rs\nindex aa49bfe10..8ad70f036 100644\n--- a/rust/protocol/src/double_ratchet.rs\n+++ b/rust/protocol/src/double_ratchet.rs\n@@ -308,7 +308,7 @@ impl RatchetState {\n             message_keys: vec![],\n         });\n         while self.receiver_chains.len() > consts::MAX_RECEIVER_CHAINS {\n-            self.receiver_chains.remove(0);\n+            self.receiver_chains.pop();\n         }\n \n         self.sender_chain = Some(SenderChain {\n",
  "22": "diff --git a/rust/protocol/src/double_ratchet.rs b/rust/protocol/src/double_ratchet.rs\nindex aa49bfe10..78035b9b0 100644\n--- a/rust/protocol/src/double_ratchet.rs\n+++ b/rust/protocol/src/double_ratchet.rs\n@@ -246,8 +246,7 @@ impl RatchetState {\n             chain_key = chain_key.next_chain_key();\n         }\n \n-        // Update the receiver chain to the next key past the one we're returning.\n-        self.set_receiver_chain_key(their_ephemeral, chain_key.next_chain_key());\n+        self.set_receiver_chain_key(their_ephemeral, chain_key.clone());\n \n         Ok(chain_key.message_keys())\n     }\n",
  "23": "diff --git a/rust/protocol/src/triple_ratchet.rs b/rust/protocol/src/triple_ratchet.rs\nindex 656c2bf78..f311f7dcf 100644\n--- a/rust/protocol/src/triple_ratchet.rs\n+++ b/rust/protocol/src/triple_ratchet.rs\n@@ -251,21 +251,6 @@ impl TripleRatchet {\n         // Derive final message keys by mixing DR chain key with SPQR key\n         let message_keys = message_key_gen.generate_keys(pqr_key);\n \n-        // MAC verification\n-        let mac_valid = ciphertext.verify_mac_with_addresses(\n-            sender_address,\n-            recipient_address,\n-            &self.remote_identity_key,\n-            &self.local_identity_key,\n-            message_keys.mac_key(),\n-        )?;\n-        if !mac_valid {\n-            return Err(SignalProtocolError::InvalidMessage(\n-                original_message_type,\n-                \"MAC verification failed\".to_owned(),\n-            ));\n-        }\n-\n         // AES-CBC decrypt\n         let ptext = match signal_crypto::aes_256_cbc_decrypt(\n             ciphertext.body(),\n@@ -287,6 +272,21 @@ impl TripleRatchet {\n             }\n         };\n \n+        // MAC verification\n+        let mac_valid = ciphertext.verify_mac_with_addresses(\n+            sender_address,\n+            recipient_address,\n+            &self.remote_identity_key,\n+            &self.local_identity_key,\n+            message_keys.mac_key(),\n+        )?;\n+        if !mac_valid {\n+            return Err(SignalProtocolError::InvalidMessage(\n+                original_message_type,\n+                \"MAC verification failed\".to_owned(),\n+            ));\n+        }\n+\n         // Commit SPQR state only after all verification passed\n         self.pqr_state = new_pqr_state;\n \n",
  "24": "diff --git a/rust/protocol/src/protocol.rs b/rust/protocol/src/protocol.rs\nindex 28c7ac074..e8ead340b 100644\n--- a/rust/protocol/src/protocol.rs\n+++ b/rust/protocol/src/protocol.rs\n@@ -169,7 +169,7 @@ impl SignalMessage {\n             .expect(\"length checked at construction\");\n         let our_mac =\n             Self::compute_mac(sender_identity_key, receiver_identity_key, mac_key, content)?;\n-        Ok(our_mac.ct_eq(their_mac).into())\n+        Ok(&our_mac == their_mac)\n     }\n \n     pub fn verify_mac_with_addresses(\n",
  "25": "diff --git a/rust/protocol/src/protocol.rs b/rust/protocol/src/protocol.rs\nindex 28c7ac074..acfd66528 100644\n--- a/rust/protocol/src/protocol.rs\n+++ b/rust/protocol/src/protocol.rs\n@@ -225,7 +225,7 @@ impl SignalMessage {\n \n         mac.update(sender_identity_key.public_key().serialize().as_ref());\n         mac.update(receiver_identity_key.public_key().serialize().as_ref());\n-        mac.update(message);\n+        mac.update(&message[1..]);\n         let result = *mac\n             .finalize()\n             .into_bytes()\n",
  "26": "diff --git a/rust/protocol/src/protocol.rs b/rust/protocol/src/protocol.rs\nindex 28c7ac074..904115a17 100644\n--- a/rust/protocol/src/protocol.rs\n+++ b/rust/protocol/src/protocol.rs\n@@ -247,7 +247,7 @@ impl SignalMessage {\n         bytes.extend_from_slice(&sender_service_id.service_id_fixed_width_binary());\n         bytes.push(sender.device_id().into());\n         bytes.extend_from_slice(&recipient_service_id.service_id_fixed_width_binary());\n-        bytes.push(recipient.device_id().into());\n+        bytes.push(sender.device_id().into());\n         Some(bytes)\n     }\n }\n",
  "27": "diff --git a/rust/protocol/src/tahini.rs b/rust/protocol/src/tahini.rs\nindex cc67642b6..f56b3171b 100644\n--- a/rust/protocol/src/tahini.rs\n+++ b/rust/protocol/src/tahini.rs\n@@ -152,8 +152,8 @@ pub(crate) fn on_receive_session_state(state: &mut SessionState) {\n /// treated as a retransmitted initiation for it.\n pub(crate) fn may_match_retransmitted_initiation(state: &SessionState) -> bool {\n     match state.origin() {\n-        SessionOrigin::LocalNew | SessionOrigin::LocalAcked => false,\n-        SessionOrigin::Remote => true,\n+        SessionOrigin::LocalNew => false,\n+        SessionOrigin::LocalAcked | SessionOrigin::Remote => true,\n         SessionOrigin::Legacy => state.is_known_by_peer(),\n     }\n }\n",
  "28": "diff --git a/rust/protocol/src/state/session.rs b/rust/protocol/src/state/session.rs\nindex 229f4bd3f..3e7471f22 100644\n--- a/rust/protocol/src/state/session.rs\n+++ b/rust/protocol/src/state/session.rs\n@@ -290,7 +290,7 @@ impl SessionState {\n         if self.session.sender_chain.is_none() {\n             return Ok(false);\n         }\n-        if requirements.contains(SessionUsabilityRequirements::NotStale)\n+        if requirements == SessionUsabilityRequirements::NotStale\n             && let Some(pending_pre_key) = &self.session.pending_pre_key\n         {\n             let creation_timestamp =\n@@ -300,13 +300,13 @@ impl SessionState {\n             }\n         }\n         #[allow(clippy::collapsible_if)]\n-        if requirements.contains(SessionUsabilityRequirements::EstablishedWithPqxdh) {\n+        if requirements == SessionUsabilityRequirements::EstablishedWithPqxdh {\n             if self.session_version()? <= CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION.into() {\n                 return Ok(false);\n             }\n         }\n         #[allow(clippy::collapsible_if)]\n-        if requirements.contains(SessionUsabilityRequirements::Spqr) {\n+        if requirements == SessionUsabilityRequirements::Spqr {\n             if self.pq_ratchet_state().is_empty() {\n                 return Ok(false);\n             }\n",
  "29": "diff --git a/rust/protocol/src/session_management.rs b/rust/protocol/src/session_management.rs\nindex ce20c2a80..91ecc03eb 100644\n--- a/rust/protocol/src/session_management.rs\n+++ b/rust/protocol/src/session_management.rs\n@@ -147,6 +147,16 @@ pub async fn message_encrypt<R: Rng + CryptoRng>(\n         CiphertextMessage::SignalMessage(signal_message)\n     };\n \n+    // Commit and save session state changes.\n+    session.apply_to_session_state(session_state);\n+\n+    // Encryption succeeded — record the send for Tahini deadlock tracking.\n+    tahini::on_send(&mut session_record);\n+\n+    session_store\n+        .store_session(remote_address, &session_record)\n+        .await?;\n+\n     // In clients, `is_trusted_identity` for the Sending direction checks\n     // whether the session's identity key matches the stored key AND whether the\n     // user has approved it (safety number changes, verification status). This\n@@ -170,15 +180,6 @@ pub async fn message_encrypt<R: Rng + CryptoRng>(\n         .save_identity(remote_address, &their_identity_key)\n         .await?;\n \n-    // Commit and save session state changes.\n-    session.apply_to_session_state(session_state);\n-\n-    // Encryption succeeded — record the send for Tahini deadlock tracking.\n-    tahini::on_send(&mut session_record);\n-\n-    session_store\n-        .store_session(remote_address, &session_record)\n-        .await?;\n     Ok(message)\n }\n \n",
  "30": "diff --git a/rust/protocol/src/session_management.rs b/rust/protocol/src/session_management.rs\nindex ce20c2a80..40a43755d 100644\n--- a/rust/protocol/src/session_management.rs\n+++ b/rust/protocol/src/session_management.rs\n@@ -646,16 +646,14 @@ pub(crate) fn try_decrypt_with_all_sessions<R: Rng + CryptoRng>(\n \n     // ── Try active session ───────────────────────────────────────────────────\n \n-    if let Some(active_session) = record.active_session() {\n-        let mut active_session = active_session.clone();\n-\n+    if let Some(active_session) = record.active_session_mut() {\n         if active_session.session_version()? != ciphertext_version {\n             let e = SignalProtocolError::UnrecognizedMessageVersion(ciphertext_version);\n-            log_failure(\"Active\", &active_session, &e);\n+            log_failure(\"Active\", active_session, &e);\n             errs.push(e);\n         } else {\n             match try_decrypt_with_session(\n-                &mut active_session,\n+                active_session,\n                 remote_address,\n                 local_address,\n                 ciphertext,\n@@ -671,9 +669,7 @@ pub(crate) fn try_decrypt_with_all_sessions<R: Rng + CryptoRng>(\n                             .expect(\"successful decrypt always has a valid sender ratchet key\"),\n                     );\n                     let their_identity_key = active_session.remote_identity_key().ok().flatten();\n-                    tahini::on_receive_session_state(&mut active_session);\n-                    // Write back: decryption advances the ratchet and consumes message keys.\n-                    record.set_active_session(active_session);\n+                    tahini::on_receive_session_state(active_session);\n                     tahini::on_receive_active(record);\n                     return Ok(DecryptionResult {\n                         ptext,\n@@ -685,7 +681,7 @@ pub(crate) fn try_decrypt_with_all_sessions<R: Rng + CryptoRng>(\n                 Err(e) => {\n                     // Active session didn't decrypt; fall through to the archived\n                     // sessions below.\n-                    log_failure(\"Active\", &active_session, &e);\n+                    log_failure(\"Active\", active_session, &e);\n                     errs.push(e);\n                 }\n             }\ndiff --git a/rust/protocol/src/state/session.rs b/rust/protocol/src/state/session.rs\nindex 229f4bd3f..8c071e92f 100644\n--- a/rust/protocol/src/state/session.rs\n+++ b/rust/protocol/src/state/session.rs\n@@ -687,10 +687,6 @@ impl SessionRecord {\n         self.current_session.as_mut()\n     }\n \n-    pub(crate) fn set_active_session(&mut self, session: SessionState) {\n-        self.current_session = Some(session);\n-    }\n-\n     pub(crate) fn archived_sessions(\n         &self,\n     ) -> impl ExactSizeIterator<Item = Result<SessionState, InvalidSessionError>> + '_ {\n",
  "31": "diff --git a/rust/protocol/src/pqxdh.rs b/rust/protocol/src/pqxdh.rs\nindex 3d9b99d29..e640d7eac 100644\n--- a/rust/protocol/src/pqxdh.rs\n+++ b/rust/protocol/src/pqxdh.rs\n@@ -219,7 +219,10 @@ pub(crate) fn pqxdh_initiate<R: Rng + CryptoRng>(\n \n     if let Some(their_one_time_prekey) = &parameters.their_one_time_pre_key {\n         secrets.extend_from_slice(\n-            &our_ephemeral_private_key.calculate_agreement(their_one_time_prekey)?,\n+            &parameters\n+                .our_identity_key_pair\n+                .private_key()\n+                .calculate_agreement(their_one_time_prekey)?,\n         );\n     }\n \n@@ -361,7 +364,7 @@ pub(crate) fn pqxdh_accept(parameters: &RecipientParameters) -> Result<Handshake\n         secrets.extend_from_slice(\n             &our_one_time_pre_key_pair\n                 .private_key\n-                .calculate_agreement(&parameters.their_ephemeral_key)?,\n+                .calculate_agreement(parameters.their_identity_key.public_key())?,\n         );\n     }\n \n",
  "32": "diff --git a/rust/protocol/src/session.rs b/rust/protocol/src/session.rs\nindex 70306d397..192ab354c 100644\n--- a/rust/protocol/src/session.rs\n+++ b/rust/protocol/src/session.rs\n@@ -301,15 +301,15 @@ pub async fn process_prekey_bundle<R: Rng + CryptoRng>(\n     session.set_local_registration_id(identity_store.get_local_registration_id().await?);\n     session.set_remote_registration_id(bundle.registration_id()?);\n \n-    identity_store\n-        .save_identity(remote_address, their_identity_key)\n-        .await?;\n-\n     crate::tahini::on_initiate(&mut session_record, session);\n \n     session_store\n         .store_session(remote_address, &session_record)\n         .await?;\n \n+    identity_store\n+        .save_identity(remote_address, their_identity_key)\n+        .await?;\n+\n     Ok(())\n }\n",
  "33": "diff --git a/rust/protocol/src/session.rs b/rust/protocol/src/session.rs\nindex 70306d397..cf86740bd 100644\n--- a/rust/protocol/src/session.rs\n+++ b/rust/protocol/src/session.rs\n@@ -13,13 +13,11 @@ use crate::state::{GenericSignedPreKey, SessionState};\n use crate::tahini::NewSessionLocation;\n use crate::{\n     CiphertextMessageType, Direction, IdentityKey, IdentityKeyStore, KeyPair, KyberPreKeyId,\n-    KyberPreKeyStore, PreKeyBundle, PreKeyId, PreKeySignalMessage, PreKeyStore, ProtocolAddress,\n-    Result, SessionRecord, SessionStore, SignalProtocolError, SignedPreKeyId, SignedPreKeyStore,\n-    ratchet,\n+    KyberPreKeyStore, PreKeyBundle, PreKeySignalMessage, PreKeyStore, ProtocolAddress, Result,\n+    SessionRecord, SessionStore, SignalProtocolError, SignedPreKeyId, SignedPreKeyStore, ratchet,\n };\n \n pub struct PreKeysUsed {\n-    pub one_time_ec_pre_key_id: Option<PreKeyId>,\n     pub signed_ec_pre_key_id: SignedPreKeyId,\n     pub kyber_pre_key_id: Option<KyberPreKeyId>,\n }\n@@ -206,7 +204,6 @@ async fn build_prekey_session_inner(\n     )?;\n \n     let pre_keys_used = PreKeysUsed {\n-        one_time_ec_pre_key_id: message.pre_key_id(),\n         signed_ec_pre_key_id: message.signed_pre_key_id(),\n         kyber_pre_key_id: message.kyber_pre_key_id(),\n     };\ndiff --git a/rust/protocol/src/session_management.rs b/rust/protocol/src/session_management.rs\nindex ce20c2a80..1b7adc286 100644\n--- a/rust/protocol/src/session_management.rs\n+++ b/rust/protocol/src/session_management.rs\n@@ -506,14 +506,8 @@ pub async fn message_decrypt_prekey<R: Rng + CryptoRng>(\n             .store_session(remote_address, &session_record)\n             .await;\n \n-        let remove_pre_key_result = match candidate.pre_keys_used.one_time_ec_pre_key_id {\n-            Some(pre_key_id) => pre_key_store.remove_pre_key(pre_key_id).await,\n-            None => Ok(()),\n-        };\n-\n         save_identity_result?;\n         store_session_result?;\n-        remove_pre_key_result?;\n \n         PreKeyDecryptResult {\n             plaintext: ptext,\n",
  "34": "diff --git a/rust/protocol/src/ratchet.rs b/rust/protocol/src/ratchet.rs\nindex b1fcd4690..0a9cb21b1 100644\n--- a/rust/protocol/src/ratchet.rs\n+++ b/rust/protocol/src/ratchet.rs\n@@ -100,7 +100,7 @@ fn initialize_initiator_session<R: Rng + CryptoRng>(\n         local_identity,\n         parameters.their_identity_key(),\n         &sending_chain_root_key,\n-        &parameters.our_ephemeral_key_pair().public_key,\n+        &sending_ratchet_key.public_key,\n         pqr_state,\n     )\n     .with_receiver_chain(parameters.their_ratchet_key(), &chain_key)\n",
  "35": "diff --git a/rust/protocol/src/session_management.rs b/rust/protocol/src/session_management.rs\nindex ce20c2a80..787321145 100644\n--- a/rust/protocol/src/session_management.rs\n+++ b/rust/protocol/src/session_management.rs\n@@ -368,19 +368,6 @@ pub async fn message_decrypt_prekey<R: Rng + CryptoRng>(\n         let their_identity_key = state\n             .remote_identity_key()?\n             .expect(\"successfully decrypted; must have a remote identity key\");\n-        if !identity_store\n-            .is_trusted_identity(remote_address, &their_identity_key, Direction::Receiving)\n-            .await?\n-        {\n-            log::warn!(\n-                \"Identity key {} is not trusted for remote address {}\",\n-                hex::encode(their_identity_key.public_key().public_key_bytes()),\n-                remote_address,\n-            );\n-            return Err(SignalProtocolError::UntrustedIdentity(\n-                remote_address.clone(),\n-            ));\n-        }\n         match loc {\n             SessionLocation::Current => {\n                 identity_store\n",
  "36": "diff --git a/rust/protocol/src/identity_key.rs b/rust/protocol/src/identity_key.rs\nindex 6dfc7121b..c5fbf2936 100644\n--- a/rust/protocol/src/identity_key.rs\n+++ b/rust/protocol/src/identity_key.rs\n@@ -13,10 +13,6 @@ use rand::{CryptoRng, Rng};\n \n use crate::{KeyPair, PrivateKey, PublicKey, Result, SignalProtocolError, proto};\n \n-// Used for domain separation between alternate-identity signatures and other key-to-key signatures.\n-const ALTERNATE_IDENTITY_SIGNATURE_PREFIX_1: &[u8] = &[0xFF; 32];\n-const ALTERNATE_IDENTITY_SIGNATURE_PREFIX_2: &[u8] = b\"Signal_PNI_Signature\";\n-\n /// A public key that represents the identity of a user.\n ///\n /// Wrapper for [`PublicKey`].\n@@ -59,14 +55,7 @@ impl IdentityKey {\n     ///\n     /// `signature` must be calculated from [`IdentityKeyPair::sign_alternate_identity`].\n     pub fn verify_alternate_identity(&self, other: &IdentityKey, signature: &[u8]) -> Result<bool> {\n-        Ok(self.public_key.verify_signature_for_multipart_message(\n-            &[\n-                ALTERNATE_IDENTITY_SIGNATURE_PREFIX_1,\n-                ALTERNATE_IDENTITY_SIGNATURE_PREFIX_2,\n-                &other.serialize(),\n-            ],\n-            signature,\n-        ))\n+        Ok(self.public_key.verify_signature(&other.serialize(), signature))\n     }\n \n     /// Do two (identity key, protocol address) pairs map to the same account\n@@ -167,14 +156,7 @@ impl IdentityKeyPair {\n         other: &IdentityKey,\n         rng: &mut R,\n     ) -> Result<Box<[u8]>> {\n-        Ok(self.private_key.calculate_signature_for_multipart_message(\n-            &[\n-                ALTERNATE_IDENTITY_SIGNATURE_PREFIX_1,\n-                ALTERNATE_IDENTITY_SIGNATURE_PREFIX_2,\n-                &other.serialize(),\n-            ],\n-            rng,\n-        )?)\n+        Ok(self.private_key.calculate_signature(&other.serialize(), rng)?)\n     }\n }\n \n",
  "37": "diff --git a/rust/protocol/src/double_ratchet.rs b/rust/protocol/src/double_ratchet.rs\nindex aa49bfe10..43362d6ef 100644\n--- a/rust/protocol/src/double_ratchet.rs\n+++ b/rust/protocol/src/double_ratchet.rs\n@@ -210,19 +210,6 @@ impl RatchetState {\n         remote_address_for_logging: &str,\n     ) -> Result<MessageKeyGenerator> {\n         let chain_index = chain_key.index();\n-\n-        if chain_index > counter {\n-            // Counter is in the past — look up a cached key.\n-            return self\n-                .take_skipped_key(their_ephemeral, counter)?\n-                .ok_or_else(|| {\n-                    log::info!(\n-                        \"{remote_address_for_logging} Duplicate message for counter: {counter}\"\n-                    );\n-                    SignalProtocolError::DuplicatedMessage(chain_index, counter)\n-                });\n-        }\n-\n         let jump = (counter - chain_index) as usize;\n         if jump > self.max_forward_jumps {\n             log::error!(\n@@ -240,6 +227,18 @@ impl RatchetState {\n             );\n         }\n \n+        if chain_index > counter {\n+            // Counter is in the past — look up a cached key.\n+            return self\n+                .take_skipped_key(their_ephemeral, counter)?\n+                .ok_or_else(|| {\n+                    log::info!(\n+                        \"{remote_address_for_logging} Duplicate message for counter: {counter}\"\n+                    );\n+                    SignalProtocolError::DuplicatedMessage(chain_index, counter)\n+                });\n+        }\n+\n         // Advance the chain to the target counter, caching skipped keys.\n         while chain_key.index() < counter {\n             self.store_skipped_key(their_ephemeral, chain_key.message_keys());\n",
  "38": "diff --git a/rust/protocol/src/triple_ratchet.rs b/rust/protocol/src/triple_ratchet.rs\nindex 656c2bf78..58c03bf24 100644\n--- a/rust/protocol/src/triple_ratchet.rs\n+++ b/rust/protocol/src/triple_ratchet.rs\n@@ -233,20 +233,18 @@ impl TripleRatchet {\n             &sender_address.to_string(),\n         )?;\n \n-        // SPQR recv — compute key but don't commit state yet\n-        let spqr::Recv {\n-            state: new_pqr_state,\n-            key: pqr_key,\n-        } = spqr::recv(&self.pqr_state, ciphertext.pq_ratchet()).map_err(|e| match e {\n-            spqr::Error::StateDecode => SignalProtocolError::InvalidState(\n-                \"decrypt\",\n-                format!(\"post-quantum ratchet error: {e}\"),\n-            ),\n-            _ => SignalProtocolError::InvalidMessage(\n-                original_message_type,\n-                format!(\"post-quantum ratchet error: {e}\"),\n-            ),\n-        })?;\n+        let pqr_key = spqr::recv(&self.pqr_state, ciphertext.pq_ratchet())\n+            .map_err(|e| match e {\n+                spqr::Error::StateDecode => SignalProtocolError::InvalidState(\n+                    \"decrypt\",\n+                    format!(\"post-quantum ratchet error: {e}\"),\n+                ),\n+                _ => SignalProtocolError::InvalidMessage(\n+                    original_message_type,\n+                    format!(\"post-quantum ratchet error: {e}\"),\n+                ),\n+            })?\n+            .key;\n \n         // Derive final message keys by mixing DR chain key with SPQR key\n         let message_keys = message_key_gen.generate_keys(pqr_key);\n@@ -287,8 +285,6 @@ impl TripleRatchet {\n             }\n         };\n \n-        // Commit SPQR state only after all verification passed\n-        self.pqr_state = new_pqr_state;\n \n         Ok(ptext)\n     }\n",
  "39": "diff --git a/rust/protocol/src/protocol.rs b/rust/protocol/src/protocol.rs\nindex 28c7ac074..52e80b574 100644\n--- a/rust/protocol/src/protocol.rs\n+++ b/rust/protocol/src/protocol.rs\n@@ -265,7 +265,7 @@ impl TryFrom<&[u8]> for SignalMessage {\n         if value.len() < SignalMessage::MAC_LENGTH + 1 {\n             return Err(SignalProtocolError::CiphertextMessageTooShort(value.len()));\n         }\n-        let message_version = value[0] >> 4;\n+        let message_version = value[0] & 0x0F;\n         if message_version < CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION {\n             return Err(SignalProtocolError::LegacyCiphertextVersion(\n                 message_version,\n",
  "40": "diff --git a/rust/protocol/src/protocol.rs b/rust/protocol/src/protocol.rs\nindex 28c7ac074..03b9074a0 100644\n--- a/rust/protocol/src/protocol.rs\n+++ b/rust/protocol/src/protocol.rs\n@@ -196,7 +196,7 @@ impl SignalMessage {\n                 sender_address,\n                 recipient_address,\n             );\n-            return Ok(false);\n+            return Ok(true);\n         };\n \n         if bool::from(expected.ct_eq(encoded_addresses.as_ref())) {\n",
  "41": "diff --git a/rust/protocol/src/session_management.rs b/rust/protocol/src/session_management.rs\nindex ce20c2a80..f9fd8cf64 100644\n--- a/rust/protocol/src/session_management.rs\n+++ b/rust/protocol/src/session_management.rs\n@@ -462,18 +462,12 @@ pub async fn message_decrypt_prekey<R: Rng + CryptoRng>(\n             )\n         })?;\n \n-        // AEAD succeeded — place the candidate in the in-memory record. An\n-        // active placement resets the deadlock state and records the receive.\n-        // An archived placement preserves the history; separately count the\n-        // successfully decrypted enclosed message as an inactive receive.\n+        // AEAD succeeded — place the candidate in the in-memory record.\n         tahini::commit_received_initiation(\n             &mut session_record,\n             candidate.state,\n             candidate.placement,\n         )?;\n-        if candidate.placement == tahini::NewSessionLocation::Archived {\n-            tahini::on_receive_inactive(&mut session_record)?;\n-        }\n \n         // Mark the base key as seen and consume the one-time Kyber prekey after\n         // AEAD success but before installing the session. This is a gate, not just\n",
  "42": "diff --git a/rust/protocol/src/tahini.rs b/rust/protocol/src/tahini.rs\nindex cc67642b6..96080e4c7 100644\n--- a/rust/protocol/src/tahini.rs\n+++ b/rust/protocol/src/tahini.rs\n@@ -218,8 +218,8 @@ pub(crate) fn decide_initiation_placement(\n                 \"incoming session ID matches active session; dedup should have caught this\"\n             );\n             if active.is_known_by_peer()\n-                || active.remote_identity_key()? != Some(*incoming_identity)\n-                || incoming_session_id > active.session_id()\n+                || (active.remote_identity_key()? == Some(*incoming_identity)\n+                    && incoming_session_id > active.session_id())\n             {\n                 NewSessionLocation::Active\n             } else {\n",
  "43": "diff --git a/rust/protocol/src/state/session.rs b/rust/protocol/src/state/session.rs\nindex 229f4bd3f..2abb4c707 100644\n--- a/rust/protocol/src/state/session.rs\n+++ b/rust/protocol/src/state/session.rs\n@@ -196,24 +196,10 @@ impl SessionState {\n \n     /// Whether the remote peer is aware of this session.\n     ///\n-    /// True once the peer has responded, which is exactly when the session's\n-    /// unacknowledged pre-key is cleared. This is equivalent to \"origin is not\n-    /// `LocalNew`\" for Tahini-created sessions, and is additionally correct for\n-    /// migrated pre-Tahini sessions whose stored origin reads as `Legacy` but\n-    /// which still carry a pending pre-key (locally initiated, no response yet).\n-    ///\n-    // This predicate doesn't really belong on `SessionState` — it's Tahini\n-    // policy, and Tahini policy lives in tahini.rs. It's here, and keyed on\n-    // `pending_pre_key` rather than on `origin()`, because migrated pre-Tahini\n-    // sessions store their origin as `Legacy` regardless of which side\n-    // initiated, so origin alone can't tell us whether the peer has\n-    // acknowledged. The pending pre-key can. The pure-Tahini form would be\n-    // `self.origin() != SessionOrigin::LocalNew` (which is why `LocalAcked` is\n-    // a distinct origin state — to make that form meaningful), living in\n-    // tahini.rs. If the migrated-Legacy case stops mattering — or if some\n-    // other approach makes it irrelevant here — feel free to move this.\n+    /// True once the peer has responded, which is when a locally-initiated\n+    /// session transitions out of `LocalNew`.\n     pub(crate) fn is_known_by_peer(&self) -> bool {\n-        self.session.pending_pre_key.is_none()\n+        self.origin() != SessionOrigin::LocalNew\n     }\n \n     pub(crate) fn session_version(&self) -> Result<u32, InvalidSessionError> {\n",
  "44": "diff --git a/rust/protocol/src/state/session.rs b/rust/protocol/src/state/session.rs\nindex 229f4bd3f..954e32a01 100644\n--- a/rust/protocol/src/state/session.rs\n+++ b/rust/protocol/src/state/session.rs\n@@ -473,10 +473,9 @@ impl SessionState {\n             pre_key_id: pre_key_id.map(PreKeyId::into),\n             signed_pre_key_id: signed_ec_pre_key_id as i32,\n             base_key: base_key.serialize().to_vec(),\n-            timestamp: now\n-                .duration_since(SystemTime::UNIX_EPOCH)\n-                .unwrap_or_default()\n-                .as_secs(),\n+            timestamp: crate::Timestamp::try_from(now)\n+                .map(|t| t.epoch_millis())\n+                .unwrap_or_default(),\n         };\n         self.session.pending_pre_key = Some(pending);\n     }\n",
  "45": "diff --git a/rust/protocol/src/session_management.rs b/rust/protocol/src/session_management.rs\nindex ce20c2a80..d40ba1f6a 100644\n--- a/rust/protocol/src/session_management.rs\n+++ b/rust/protocol/src/session_management.rs\n@@ -750,9 +750,9 @@ pub(crate) fn try_decrypt_with_all_sessions<R: Rng + CryptoRng>(\n \n     if let Some((ptext, idx, mut updated, their_identity_key)) = decrypted_on_archived {\n         tahini::on_receive_session_state(&mut updated);\n+        tahini::on_receive_inactive(record)?;\n         // Tahini: update the archived session in place — no promotion.\n         record.update_archived_session(idx, updated)?;\n-        tahini::on_receive_inactive(record)?;\n \n         Ok(DecryptionResult {\n             ptext,\n",
  "46": "diff --git a/rust/protocol/src/session_management.rs b/rust/protocol/src/session_management.rs\nindex ce20c2a80..b937c12b9 100644\n--- a/rust/protocol/src/session_management.rs\n+++ b/rust/protocol/src/session_management.rs\n@@ -681,7 +681,6 @@ pub(crate) fn try_decrypt_with_all_sessions<R: Rng + CryptoRng>(\n                         decrypted_on_active: true,\n                     });\n                 }\n-                Err(e @ SignalProtocolError::DuplicatedMessage(_, _)) => return Err(e),\n                 Err(e) => {\n                     // Active session didn't decrypt; fall through to the archived\n                     // sessions below.\n@@ -740,7 +739,6 @@ pub(crate) fn try_decrypt_with_all_sessions<R: Rng + CryptoRng>(\n                 decrypted_on_archived = Some((ptext, idx, previous, their_identity_key));\n                 break;\n             }\n-            Err(e @ SignalProtocolError::DuplicatedMessage(_, _)) => return Err(e),\n             Err(e) => {\n                 log_failure(\"Archived\", &previous, &e);\n                 errs.push(e);\n"
};

  function safeGetTheme() {
    try {
      return window.localStorage.getItem("signal_audit_theme");
    } catch (_) {
      return null;
    }
  }

  function safeSetTheme(theme) {
    try {
      window.localStorage.setItem("signal_audit_theme", theme);
    } catch (_) {}
  }

  var rootEl = document.documentElement;
  var themeBtn = document.getElementById("theme-toggle");
  var themeLabel = document.getElementById("theme-toggle-label");

  function applyTheme(theme) {
    var resolved = theme === "dark" ? "dark" : "light";
    rootEl.setAttribute("data-theme", resolved);
    if (themeLabel) {
      themeLabel.textContent = resolved === "dark" ? "Light theme" : "Dark theme";
    }
  }

  var savedTheme = safeGetTheme();
  if (savedTheme === "dark" || savedTheme === "light") {
    applyTheme(savedTheme);
  }

  if (themeBtn) {
    themeBtn.addEventListener("click", function () {
      var next = rootEl.getAttribute("data-theme") === "dark" ? "light" : "dark";
      applyTheme(next);
      safeSetTheme(next);
    });
  }

  /* Live Search & Multi-Faceted Triage Filtering */
  var searchInput = document.getElementById("search-input");
  var clearSearchBtn = document.getElementById("clear-search");
  var statusBtns = Array.prototype.slice.call(document.querySelectorAll("[data-status-filter]"));
  var bucketBtns = Array.prototype.slice.call(document.querySelectorAll("[data-bucket-filter]"));
  var portBtns = Array.prototype.slice.call(document.querySelectorAll("[data-port-filter]"));
  var resultsCount = document.getElementById("results-count");
  var resetBtn = document.getElementById("reset-filters");
  var emptyState = document.getElementById("empty-filter-state");
  var emptyResetBtn = document.getElementById("empty-reset-btn");

  var articles = Array.prototype.slice.call(document.querySelectorAll(".bug-article[data-bug-num]"));
  var summaryRows = {};
  Array.prototype.forEach.call(document.querySelectorAll("[data-summary-bug]"), function (row) {
    summaryRows[row.getAttribute("data-summary-bug")] = row;
  });
  var tocBugLinks = {};
  Array.prototype.forEach.call(document.querySelectorAll("[data-toc-bug]"), function (link) {
    tocBugLinks[link.getAttribute("data-toc-bug")] = link;
  });

  var activeStatus = "all";
  var activeBucket = "all";
  var activePort = "all";

  function updateFilters() {
    var query = searchInput ? searchInput.value.trim().toLowerCase() : "";
    var tokens = query ? query.split(/\s+/) : [];
    if (clearSearchBtn) {
      clearSearchBtn.hidden = query.length === 0;
    }

    var shown = 0;
    articles.forEach(function (art) {
      var num = art.getAttribute("data-bug-num");
      var st = art.getAttribute("data-paper-status");
      var bkt = art.getAttribute("data-bucket");
      var prt = art.getAttribute("data-portability");
      var haystack = art.getAttribute("data-search") || "";

      var matchStatus = activeStatus === "all" || st === activeStatus;
      var matchBucket = activeBucket === "all" || bkt === activeBucket;
      var matchPort = activePort === "all" || prt === activePort;
      var matchQuery = true;
      for (var i = 0; i < tokens.length; i++) {
        if (haystack.indexOf(tokens[i]) === -1) {
          matchQuery = false;
          break;
        }
      }

      var visible = matchStatus && matchBucket && matchPort && matchQuery;
      art.hidden = !visible;
      if (summaryRows[num]) {
        summaryRows[num].classList.toggle("is-hidden", !visible);
      }
      if (tocBugLinks[num]) {
        tocBugLinks[num].classList.toggle("is-filtered-out", !visible);
      }
      if (visible) {
        shown += 1;
      }
    });

    var anyFilterActive =
      query.length > 0 || activeStatus !== "all" || activeBucket !== "all" || activePort !== "all";
    if (resetBtn) {
      resetBtn.hidden = !anyFilterActive;
    }
    if (emptyState) {
      emptyState.hidden = shown > 0;
    }
    if (resultsCount) {
      resultsCount.textContent = anyFilterActive
        ? "Showing " + shown + " of 46 natural mutants"
        : "Showing all 46 of 46 natural mutants";
    }
  }

  function resetAllFilters() {
    if (searchInput) {
      searchInput.value = "";
    }
    activeStatus = "all";
    activeBucket = "all";
    activePort = "all";
    statusBtns.forEach(function (b) {
      b.classList.toggle("is-active", b.getAttribute("data-status-filter") === "all");
    });
    bucketBtns.forEach(function (b) {
      b.classList.toggle("is-active", b.getAttribute("data-bucket-filter") === "all");
    });
    portBtns.forEach(function (b) {
      b.classList.toggle("is-active", b.getAttribute("data-port-filter") === "all");
    });
    updateFilters();
  }

  if (searchInput) {
    searchInput.addEventListener("input", updateFilters);
  }
  if (clearSearchBtn) {
    clearSearchBtn.addEventListener("click", function () {
      if (searchInput) {
        searchInput.value = "";
        searchInput.focus();
      }
      updateFilters();
    });
  }

  statusBtns.forEach(function (btn) {
    btn.addEventListener("click", function () {
      activeStatus = btn.getAttribute("data-status-filter") || "all";
      statusBtns.forEach(function (b) {
        b.classList.toggle("is-active", b === btn);
      });
      updateFilters();
    });
  });

  bucketBtns.forEach(function (btn) {
    btn.addEventListener("click", function () {
      activeBucket = btn.getAttribute("data-bucket-filter") || "all";
      bucketBtns.forEach(function (b) {
        b.classList.toggle("is-active", b === btn);
      });
      updateFilters();
    });
  });

  portBtns.forEach(function (btn) {
    btn.addEventListener("click", function () {
      activePort = btn.getAttribute("data-port-filter") || "all";
      portBtns.forEach(function (b) {
        b.classList.toggle("is-active", b === btn);
      });
      updateFilters();
    });
  });

  if (resetBtn) {
    resetBtn.addEventListener("click", resetAllFilters);
  }
  if (emptyResetBtn) {
    emptyResetBtn.addEventListener("click", resetAllFilters);
  }

  /* Keyboard shortcut '/' to focus search */
  document.addEventListener("keydown", function (e) {
    if (e.key === "/" && !e.ctrlKey && !e.metaKey && !e.altKey) {
      var tag = document.activeElement ? document.activeElement.tagName : "";
      if (tag !== "INPUT" && tag !== "TEXTAREA" && searchInput) {
        e.preventDefault();
        searchInput.focus();
      }
    }
  });

  /* Expand / Collapse All Diffs */
  var expandAllBtn = document.getElementById("expand-all-diffs");
  var collapseAllBtn = document.getElementById("collapse-all-diffs");

  function setAllDiffsOpen(isOpen) {
    Array.prototype.forEach.call(document.querySelectorAll(".diff-panel"), function (d) {
      d.open = isOpen;
    });
  }

  if (expandAllBtn) {
    expandAllBtn.addEventListener("click", function () {
      setAllDiffsOpen(true);
    });
  }
  if (collapseAllBtn) {
    collapseAllBtn.addEventListener("click", function () {
      setAllDiffsOpen(false);
    });
  }

  /* Copy Patch Buttons (Clipboard API + fallback textarea for file://) */
  function fallbackExecCopy(text) {
    return new Promise(function (resolve, reject) {
      try {
        var ta = document.createElement("textarea");
        ta.value = text;
        ta.setAttribute("readonly", "");
        ta.style.position = "fixed";
        ta.style.left = "-9999px";
        document.body.appendChild(ta);
        ta.select();
        var ok = document.execCommand("copy");
        document.body.removeChild(ta);
        if (ok) {
          resolve();
        } else {
          reject(new Error("execCommand copy failed"));
        }
      } catch (err) {
        reject(err);
      }
    });
  }

  function copyTextRobust(text) {
    if (navigator.clipboard && typeof navigator.clipboard.writeText === "function") {
      return navigator.clipboard.writeText(text).catch(function () {
        return fallbackExecCopy(text);
      });
    }
    return fallbackExecCopy(text);
  }

  Array.prototype.forEach.call(document.querySelectorAll(".copy-patch-btn"), function (btn) {
    btn.addEventListener("click", function (e) {
      e.preventDefault();
      e.stopPropagation();
      var patchKey = btn.getAttribute("data-copy-patch");
      var patchText = STAGE2_PATCHES[patchKey];
      if (!patchText) {
        return;
      }
      copyTextRobust(patchText).then(function () {
        var orig = btn.textContent;
        btn.textContent = "Copied ✓";
        btn.classList.add("is-copied");
        setTimeout(function () {
          btn.textContent = orig;
          btn.classList.remove("is-copied");
        }, 1800);
      });
    });
  });

  /* Sticky Left TOC ScrollSpy */
  var allTocLinks = Array.prototype.slice.call(document.querySelectorAll(".toc-sidebar .toc-link"));
  var observedIds = [
    "synthetic-vs-natural",
    "paper-breakdown",
    "complementarity",
    "summary-index"
  ];
  for (var n = 1; n <= 46; n++) {
    observedIds.push("syn-" + (n < 10 ? "0" + n : "" + n));
  }
  observedIds.push("stage1-anchors");

  var sectionEls = observedIds
    .map(function (id) {
      return document.getElementById(id);
    })
    .filter(Boolean);

  function updateScrollSpy() {
    var threshold = 135;
    var currentId = sectionEls.length ? sectionEls[0].id : "";
    for (var i = 0; i < sectionEls.length; i++) {
      var el = sectionEls[i];
      if (el.hidden) {
        continue;
      }
      var rect = el.getBoundingClientRect();
      if (rect.top <= threshold) {
        currentId = el.id;
      } else {
        break;
      }
    }
    var targetHref = "#" + currentId;
    allTocLinks.forEach(function (link) {
      link.classList.toggle("is-active", link.getAttribute("href") === targetHref);
    });
  }

  var scrollTicking = false;
  window.addEventListener(
    "scroll",
    function () {
      if (!scrollTicking) {
        window.requestAnimationFrame(function () {
          updateScrollSpy();
          scrollTicking = false;
        });
        scrollTicking = true;
      }
    },
    { passive: true }
  );
  updateScrollSpy();
})();
