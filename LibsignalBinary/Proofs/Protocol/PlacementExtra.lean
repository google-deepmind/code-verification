/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Supplemental `Protocol` Symbol Placement & Forwarding (`LibsignalBinary.Proofs.Protocol.PlacementExtra`)

Covers the 1-instruction `libsignal_core::curve::curve25519::PrivateKey::derive_public_key_bytes`
tail-call forwarder (`b <x25519_dalek::PublicKey as From<&StaticSecret>>::from`) invoked by
`libsignal_cli_handshake::initiate` and `try_decrypt_with_state` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PlacementExtra

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent CodeAtomLoaded)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Generated.Protocol (
  rNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytesAtom
)

/-- Mangled symbol of `libsignal_core::curve::curve25519::PrivateKey::derive_public_key_bytes`. -/
@[expose] def derivePublicKeyBytesSym : String :=
  "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes"

/-- Mangled symbol of `<x25519_dalek::PublicKey as From<&StaticSecret>>::from` in `CryptoAtoms`. -/
@[expose] def x25519PublicFromStaticSym : String :=
  "_RNvXs8_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_12StaticSecretE4from"

abbrev derivePubKeyBytesAtom :=
  rNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytesAtom

/-- Static symbol-to-atom, definedness, and veneer-absence invariants for `derive_public_key_bytes`
(all fields default to `:= by decide`). -/
structure ProtocolPlacementExtra (pl : LinkPlacement) : Prop where
  sym_derive_public_key_bytes :
    pl.symAddr derivePublicKeyBytesSym = pl.atomAddr derivePubKeyBytesAtom.id := by decide
  ndef_x25519_pub_from_static :
    pl.undefWeak x25519PublicFromStaticSym = false := by decide
  ven_derive_pub_tail :
    pl.veneerAt derivePubKeyBytesAtom.id 0x0 = none := by decide

/-- Persistent code atom for `derive_public_key_bytes`. -/
@[expose] def ProtocolExtraCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded derivePubKeyBytesAtom pl

instance instSepPersistentProtocolExtraCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolExtraCtx pl) := by
  unfold ProtocolExtraCtx
  infer_instance

/-- Polymorphic `AbiCallOk` forwarding proof for `derive_public_key_bytes` (`b +0x0` tail-call to
`x25519PublicFromStaticSym`) (`0-sorry`). -/
theorem derive_public_key_bytes_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (spec : AbiSpec) (hfx16 : spec.FrameX16)
    (hpl : ProtocolPlacementExtra pl)
    (hctx : ctx ⊢ ProtocolExtraCtx pl)
    (hcallee : AbiCallOk onExit (pl.symAddr x25519PublicFromStaticSym) ctx spec) :
    AbiCallOk onExit (pl.atomAddr derivePubKeyBytesAtom.id) ctx spec := by
  have hcode : ctx ⊢ ProtocolExtraCtx pl := hctx
  unfold ProtocolExtraCtx at hcode
  have hndef := hpl.ndef_x25519_pub_from_static
  have hven := hpl.ven_derive_pub_tail
  have _ := hfx16
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  sym_call hcallee

/-- Symbol-addressed `AbiCallOk` contract for `derive_public_key_bytes` (`0-sorry`). -/
theorem derive_public_key_bytes_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (spec : AbiSpec) (hfx16 : spec.FrameX16)
    (hpl : ProtocolPlacementExtra pl)
    (hctx : ctx ⊢ ProtocolExtraCtx pl)
    (hcallee : AbiCallOk onExit (pl.symAddr x25519PublicFromStaticSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr derivePublicKeyBytesSym) ctx spec := by
  rw [hpl.sym_derive_public_key_bytes]
  exact derive_public_key_bytes_atom_ok spec hfx16 hpl hctx hcallee

end LibsignalBinary.Proofs.Protocol.PlacementExtra
