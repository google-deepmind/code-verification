/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.KeygenXeddsaSignBase -- proof-setup: allow-public-import
import ProofLib
import VerifiedLibraries.MuslRust
import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Protocol.CoreVerify2a
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.KeygenScalarFromHash

/-!
# XEdDSA Signing First Half (`KeygenXeddsaSignHash1`)

Proves `XeddsaHash1Spec` for `+0x0000 .. +0x028c` of `xeddsaSignMultipartAtom`:
prologue, scalar clamping, `Coins::fill_bytes` (64 B), `a = Scalar::from_bytes_mod_order`,
`A = ([a]B).compress()`, `sign_bit = A[31]`, streaming `Sha512(0xfe ‖ 0xff^31 ‖ clamp(sk) ‖ msg ‖ Z)`,
and `r = Scalar::from_hash::<Sha512>`.

Factors the control-flow join points into three private continuations:
1. `xeddsa_finalize_234_ok` (`+0x0234 → +0x028c`): copies the 208-byte `Sha512` state to `sp + 0x380`
   and calls `Scalar::from_hash`, then cleans up stack slots into `xeddsaMidStack`;
2. `xeddsa_appendZ_overflow_1d0_ok` (`+0x01d0 → +0x028c`): handles the shared `pos ≥ 64` buffer
   overflow when appending the 64-byte nonce `Z` (`memcpy`, `compress512`, `memcpy`);
3. `xeddsa_msg_ge64_120_ok` (`+0x0120 → +0x028c`): handles `64 ≤ msg.length` multi-block streaming.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenXeddsaSignHash1

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp SepPersistent
  StackBelow emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn sepConj_assoc
  ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Common (
  clampScalarBytes edBasepoint edOrderL edSmul encodeEd leBytesToNat natToLeBytes
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoGames.LibsignalSession (PrivateKey)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (chunks128_eq_map_range)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  compress512Sym Sha512HwStorageInv sha512StateBytes sha512StateAt
  compress512Spec compress512Spec_frameX16 compress512Spec_frameX30 compress512_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes length_ed51Bytes Ed51Valid edwardsCompressSpec edwardsCompressSpec_frameX16
  edwardsCompressSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ed25519BasepointTableSym ed25519BasepointTableInnerSym
  edwardsScalarMulBasepointTableSpec edwardsScalarMulBasepointTableSpec_frameX16
  edwardsScalarMulBasepointTableSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  clampScalarBytes_props list_len32_expand bv8_forall_256
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce (
  scalarFromBytesModOrderSpec scalarFromBytesModOrderSpec_frameX16
  scalarFromBytesModOrderSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519LoadedCtx curve25519_holds curve25519LoadedCtx_edwards
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PrivateKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (chunks128)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  sha512IV sha512DigestBytes sha512FinalizeState sha512StateBytes_length
  chunks128_zero chunks128_one chunks128_append sha512Streaming_eq_sha512DigestBytes
  sha512Stream0_ge64_eq bv_lsr7_eq bv_and_mod128_eq bv_and_align128_eq
  leBytesToNat_natToLeBytes_mod_edOrderL
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length
  ratchetCoinsFillBytesUninitSpec ratchetCoinsFillBytesUninitSpec_frameX16
  ratchetCoinsFillBytesUninitSpec_frameX30 ratchet_coins_fill_bytes_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  xeddsaSignMultipartAtom cliSha512IvAtom KeygenCryptoPlacement KeygenCryptoPrimaryCtx
  KeygenCryptoLoadedCtx Sha512HasherAt scalarFromSha512State
  scalarFromHashSha512Spec scalarFromHashSha512Spec_frameX16 scalarFromHashSha512Spec_frameX30
)
open LibsignalBinary.Proofs.Cli.KeygenScalarFromHash (scalar_from_hash_sha512_atom_ok)
open LibsignalBinary.Proofs.Cli.KeygenXeddsaSignBase (
  xeddsaMidOff xeddsaPrefixBytes xeddsaSavedIvBytes xeddsaScalarA xeddsaCapA xeddsaNonceR
  XeddsaMidRegs xeddsaSaveArea xeddsaMidStack XeddsaHash1Spec
)

attribute [local irreducible] edSmul sha512CompressState

attribute [local simp]
  sha512StateBytes_length
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  compress512Spec_frameX16 compress512Spec_frameX30
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  scalarFromBytesModOrderSpec_frameX16 scalarFromBytesModOrderSpec_frameX30
  edwardsScalarMulBasepointTableSpec_frameX16 edwardsScalarMulBasepointTableSpec_frameX30
  edwardsCompressSpec_frameX16 edwardsCompressSpec_frameX30
  scalarFromHashSha512Spec_frameX16 scalarFromHashSha512Spec_frameX30

/-! ## 1. Pure Helpers & Spatial Frame Combinators -/

private def Simd8Eq (a rb : MachineRegs) : Prop :=
  a.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧ a.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
  a.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧ a.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
  a.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧ a.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
  a.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧ a.simd.v15.truncate 64 = rb.simd.v15.truncate 64

private theorem simd8_init (rb : MachineRegs) : Simd8Eq rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem simd_ch {a b rb : MachineRegs} (h : CalleeSavedPreserved a b) (e : Simd8Eq a rb) :
    Simd8Eq b rb :=
  ⟨h.d8_eq.trans e.1, h.d9_eq.trans e.2.1, h.d10_eq.trans e.2.2.1, h.d11_eq.trans e.2.2.2.1,
   h.d12_eq.trans e.2.2.2.2.1, h.d13_eq.trans e.2.2.2.2.2.1, h.d14_eq.trans e.2.2.2.2.2.2.1,
   h.d15_eq.trans e.2.2.2.2.2.2.2⟩

local macro "step_simd " hcs:ident hsimd:ident : term =>
  `(simd_ch $hcs ⟨$hsimd.1, $hsimd.2.1, $hsimd.2.2.1, $hsimd.2.2.2.1,
    $hsimd.2.2.2.2.1, $hsimd.2.2.2.2.2.1, $hsimd.2.2.2.2.2.2.1, $hsimd.2.2.2.2.2.2.2⟩)

local macro "keep_simd " hsimd:ident : term =>
  `(⟨$hsimd.1, $hsimd.2.1, $hsimd.2.2.1, $hsimd.2.2.2.1,
    $hsimd.2.2.2.2.1, $hsimd.2.2.2.2.2.1, $hsimd.2.2.2.2.2.2.1, $hsimd.2.2.2.2.2.2.2⟩)

private theorem reaches_eq_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (h : A = B) (heq : P = (A ∗ R)) (hcont : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post := by
  rw [heq, h]; exact hcont

private theorem reaches_bupd_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (h : A ⊢ |==> B) (heq : P = (A ∗ R)) (hcont : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post := by
  rw [heq]
  exact Reaches.bupd_left (Entails.trans (Carbon.sepConj_mono h Entails.rfl) (Carbon.bupd_frame_r B R)) hcont

private theorem ptsTo_demote_eq (addr : BitVec 64) (bs : List (BitVec 8)) {n : Nat}
    (hlen : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n :=
  hlen ▸ Carbon.ptsTo_uninit_of_full addr bs

private theorem ptsTo_merge_at (ptr : BitVec 64) (dq : Dfrac) (a b : List (BitVec 8)) (k : Nat)
    (hk : a.length = k) (h2 : k + b.length ≤ 2 ^ 64) :
    (ptsTo ptr dq a ∗ ptsTo (ptr + BitVec.ofNat 64 k) dq b) = ptsTo ptr dq (a ++ b) := by
  conv_rhs => rw [ptsTo_append (by omega), hk]

private theorem ptsTo_split_k (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo ptr dq bs =
      (ptsTo ptr dq (bs.take k) ∗ ptsTo (ptr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  rw [ptsTo_merge_at ptr dq (bs.take k) (bs.drop k) k (by simp; omega)
    (by simp; omega), List.take_append_drop]

private theorem reaches_materialize_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (heq : P = (ptsToUninit addr len ∗ R))
    (hcont : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post :=
  heq ▸ Reaches.materialize_uninit addr len hcont

private theorem uninit_split_at (sp : BitVec 64) (off m n : Nat)
    (hbnd : sp.toNat + (off + m + n) ≤ 2 ^ 64) :
    ptsToUninit (sp + BitVec.ofNat 64 off) (m + n) =
      (ptsToUninit (sp + BitVec.ofNat 64 off) m ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + m)) n) := by
  have ha : sp + BitVec.ofNat 64 (off + m) =
      (sp + BitVec.ofNat 64 off) + BitVec.ofNat 64 m := by bv_omega
  rw [ha, ptsToUninit_add (addr := sp + BitVec.ofNat 64 off) (m := m) (n := n) (by bv_omega)]

private theorem uninit_split_to (sp : BitVec 64) (off m off2 n tot : Nat)
    (hoff2 : off + m = off2) (htot : m + n = tot)
    (hbnd : sp.toNat + (off + tot) ≤ 2 ^ 64) :
    ptsToUninit (sp + BitVec.ofNat 64 off) tot =
      (ptsToUninit (sp + BitVec.ofNat 64 off) m ∗
       ptsToUninit (sp + BitVec.ofNat 64 off2) n) := by
  subst hoff2; subst htot; exact uninit_split_at sp off m n (by omega)

local macro "split_uninit " sp:ident off:num m:num n:num : tactic => do
  let off2 := Lean.Syntax.mkNumLit (toString (off.getNat + m.getNat))
  let tot := Lean.Syntax.mkNumLit (toString (m.getNat + n.getNat))
  `(tactic| sep_rw [Entails.of_eq (uninit_split_to $sp $off $m $off2 $n $tot rfl rfl (by omega))])

local macro "merge_uninit " sp:ident off:num m:num n:num : tactic => do
  let off2 := Lean.Syntax.mkNumLit (toString (off.getNat + m.getNat))
  let tot := Lean.Syntax.mkNumLit (toString (m.getNat + n.getNat))
  `(tactic| refine reaches_eq_frame (uninit_split_to $sp $off $m $off2 $n $tot rfl rfl
      (by omega)).symm (by sep_perm) ?_)

private theorem readSlice_16 {bs : List (BitVec 8)} (off : Nat) (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 16) 0) = (bs.drop off).take 16 := by
  unfold Carbon.Pure.readSlice
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_zero, List.take_take]
  rfl

private theorem xeddsaPrefixBytes_length : xeddsaPrefixBytes.length = 32 := by
  decide

private theorem xeddsaCapA_length (sk : PrivateKey) : (xeddsaCapA sk).length = 32 := by
  unfold xeddsaCapA encodeEd
  simp [natToLeBytes]

private theorem xeddsaScalarA_length (sk : PrivateKey) : (xeddsaScalarA sk).length = 32 := by
  unfold xeddsaScalarA
  simp [natToLeBytes]

private theorem leBytesToNat_xeddsaScalarA_lt (sk : PrivateKey) :
    leBytesToNat (xeddsaScalarA sk) < 2 ^ 255 :=
  (leBytesToNat_natToLeBytes_mod_edOrderL _).2

private theorem chunks128_spec_eq {n : Nat} {bs : List (BitVec 8)} (h : bs.length = 128 * n) :
    CryptoVerification.E2E.chunks128 bs = chunks128 n bs := by
  rw [chunks128_eq_map_range, h, show (128 * n) / 128 = n by omega]
  rfl

private theorem cliSha512IvAtom_bytes_eq :
    cliSha512IvAtom.bytes = sha512StateBytes sha512IV := by
  decide

private theorem roData_cliSha512IV_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded cliSha512IvAtom pl ⊢
      ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV) := by
  rw [← cliSha512IvAtom_bytes_eq]
  exact Carbon.roDataAtomLoaded_noRelocs (atom := cliSha512IvAtom) (pl := pl) rfl rfl

private theorem ctx_code_xeddsa {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)

private theorem ctx_ro_sha512IV {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded cliSha512IvAtom pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)

private theorem ctx_coins {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)

private theorem ctx_compress512 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ LibsignalBinary.Proofs.Crypto.Sha2.Compress512.Compress512Ctx pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)

private theorem ctx_curve25519 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ Curve25519LoadedCtx pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)

private theorem ctx_memcpy {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx RuntimeLoadedCtx; sep_cancel)

private theorem memcpy_from_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl) (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (ctx_memcpy hctx) (memcpy_uninit_sym_ok dq srcBs hpl.runtime.sym_memcpy)

private theorem readSlice_32_lo {bs : List (BitVec 8)} (off : Nat) (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 0) = (bs.drop off).take 16 := by
  unfold Carbon.Pure.readSlice
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_zero, List.take_take]
  rfl

private theorem readSlice_32_hi {bs : List (BitVec 8)} (off : Nat) (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 16) =
      (bs.drop (off + 16)).take 16 := by
  unfold Carbon.Pure.readSlice
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_take, List.drop_drop,
      List.take_take]
  rfl

private theorem readSlice_32_pair {bs : List (BitVec 8)} (off : Nat) (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 0) ++
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 16) =
      (bs.drop off).take 32 := by
  rw [readSlice_32_lo off h, readSlice_32_hi off h]
  have htd := List.take_append_drop 16 ((bs.drop off).take 32)
  rw [List.take_take, List.drop_take, List.drop_drop] at htd
  exact htd

private theorem pair_leBytes128_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  have hrs : Carbon.Pure.readSlice bs 0 32 = bs := by
    unfold Carbon.Pure.readSlice; simp [h]
  have hp := readSlice_32_pair (bs := bs) 0 (by omega)
  rw [hrs, List.drop_zero, List.take_of_length_le (by omega)] at hp
  exact hp

private theorem merge_buf128_copy (ptr : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : ptr.toNat + 128 ≤ 2 ^ 64) (hlen : bs.length = 128) :
    (ptsTo ptr .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0)) ∗
     ptsTo (ptr + 0x10#64) .full
       (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 32) 16)) ∗
     ptsTo (ptr + 0x30#64) .full
       (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 48 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 48 32) 16)) ∗
     ptsTo (ptr + 0x50#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 80 16) 0)) ∗
     ptsTo (ptr + 0x60#64) .full
       (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 96 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 96 32) 16))) =
    ptsTo ptr .full bs := by
  rw [readSlice_16 0 (by omega), readSlice_32_pair 16 (by omega),
      readSlice_32_pair 48 (by omega), readSlice_16 80 (by omega),
      readSlice_32_pair 96 (by omega)]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
      ptsTo_merge_at ptr .full _ _ 16 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at ptr .full _ _ 48 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at ptr .full _ _ 80 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at ptr .full _ _ 96 (by simp [hlen]) (by simp [hlen])]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 32 = bs.take 48 := by
    have htd := List.take_append_drop 16 (bs.take 48)
    rw [List.take_take, List.drop_take] at htd; simpa using htd
  have h2 : bs.take 48 ++ (bs.drop 48).take 32 = bs.take 80 := by
    have htd := List.take_append_drop 48 (bs.take 80)
    rw [List.take_take, List.drop_take] at htd; exact htd
  have h3 : bs.take 80 ++ (bs.drop 80).take 16 = bs.take 96 := by
    have htd := List.take_append_drop 80 (bs.take 96)
    rw [List.take_take, List.drop_take] at htd; exact htd
  have h4 : bs.take 96 ++ (bs.drop 96).take 32 = bs := by
    rw [List.take_of_length_le (by simp [hlen] : (bs.drop 96).length ≤ 32), List.take_append_drop]
  rw [h1, h2, h3, h4]

private theorem merge_st64_copy (ptr : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : ptr.toNat + 64 ≤ 2 ^ 64) (hlen : bs.length = 64) :
    (ptsTo ptr .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 0)) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16)) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 0)) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 32) 16))) =
    ptsTo ptr .full bs := by
  rw [readSlice_32_lo 0 (by omega), readSlice_32_hi 0 (by omega),
      readSlice_32_lo 32 (by omega), readSlice_32_hi 32 (by omega)]
  rw [← sepConj_assoc, ← sepConj_assoc,
      ptsTo_merge_at ptr .full _ _ 16 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at ptr .full _ _ 32 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at ptr .full _ _ 48 (by simp [hlen]) (by simp [hlen])]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 16 = bs.take 32 := by
    have htd := List.take_append_drop 16 (bs.take 32)
    rw [List.take_take, List.drop_take] at htd; simpa using htd
  have h2 : bs.take 32 ++ (bs.drop 32).take 16 = bs.take 48 := by
    have htd := List.take_append_drop 32 (bs.take 48)
    rw [List.take_take, List.drop_take] at htd; exact htd
  have h3 : bs.take 48 ++ (bs.drop 48).take 16 = bs := by
    rw [List.take_of_length_le (by simp [hlen] : (bs.drop 48).length ≤ 16), List.take_append_drop]
  rw [h1, h2, h3]

private theorem readSlice_pair32 {bs : List (BitVec 8)} (off : Nat) (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 16) 0) ++
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs (off + 16) 16) 0) =
      (bs.drop off).take 32 := by
  rw [readSlice_16 off (by omega), readSlice_16 (off + 16) (by omega)]
  have htd := List.take_append_drop 16 ((bs.drop off).take 32)
  rw [List.take_take, List.drop_take, List.drop_drop] at htd
  exact htd

private theorem sha512_append64_overflow_eq {preZ rand64 : List (BitVec 8)}
    (hrand : rand64.length = 64) (hpos : 64 ≤ preZ.length % 128) :
    let n0 := preZ.length / 128
    let pos := preZ.length % 128
    let rem0 := preZ.drop (128 * n0)
    let st0 := (chunks128 n0 (preZ.take (128 * n0))).foldl sha512CompressState sha512IV
    let full := preZ ++ rand64
    full.length / 128 = n0 + 1 ∧
      full.drop (128 * (n0 + 1)) = rand64.drop (128 - pos) ∧
      (chunks128 (n0 + 1) (full.take (128 * (n0 + 1)))).foldl sha512CompressState sha512IV =
        sha512CompressState st0 (rem0 ++ rand64.take (128 - pos)) := by
  dsimp only
  set n0 := preZ.length / 128
  set pos := preZ.length % 128
  set rem0 := preZ.drop (128 * n0)
  set full := preZ ++ rand64
  have hpos_lt : pos < 128 := Nat.mod_lt _ (by decide)
  have hlen_preZ : preZ.length = 128 * n0 + pos := by omega
  have hlen_full : full.length = 128 * (n0 + 1) + (pos - 64) := by
    simp [full, hrand]; omega
  have hdiv : full.length / 128 = n0 + 1 := by rw [hlen_full]; omega
  have hpref_len : (preZ.take (128 * n0)).length = 128 * n0 := by simp; omega
  have hrem0_len : rem0.length = pos := by simp [rem0]; omega
  have hblk_len : (rem0 ++ rand64.take (128 - pos)).length = 128 := by
    simp [hrem0_len, hrand]; omega
  have hfull_eq : full = (preZ.take (128 * n0) ++ (rem0 ++ rand64.take (128 - pos))) ++
      rand64.drop (128 - pos) := by
    dsimp only [full, rem0]
    rw [List.append_assoc, List.append_assoc, List.take_append_drop,
        ← List.append_assoc (preZ.take (128 * n0)), List.take_append_drop]
  have hhead_len : (preZ.take (128 * n0) ++ (rem0 ++ rand64.take (128 - pos))).length =
      128 * (n0 + 1) := by
    rw [List.length_append, hpref_len, hblk_len]; omega
  have htake : full.take (128 * (n0 + 1)) =
      preZ.take (128 * n0) ++ (rem0 ++ rand64.take (128 - pos)) := by
    conv_lhs => rw [hfull_eq, ← hhead_len, List.take_left]
  have hdrop : full.drop (128 * (n0 + 1)) = rand64.drop (128 - pos) := by
    conv_lhs => rw [hfull_eq, ← hhead_len, List.drop_left]
  refine ⟨hdiv, hdrop, ?_⟩
  rw [htake, chunks128_append n0 1 hpref_len (by simpa using hblk_len),
      chunks128_one hblk_len, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem sha512_append64_no_overflow_eq {preZ rand64 : List (BitVec 8)}
    (hrand : rand64.length = 64) (hpos : preZ.length % 128 < 64) :
    let n0 := preZ.length / 128
    let full := preZ ++ rand64
    full.length / 128 = n0 ∧
      full.take (128 * n0) = preZ.take (128 * n0) ∧
      full.drop (128 * n0) = preZ.drop (128 * n0) ++ rand64 := by
  dsimp only
  set n0 := preZ.length / 128
  have hle : 128 * n0 ≤ preZ.length := by omega
  have hlen : (preZ ++ rand64).length = 128 * n0 + (preZ.length % 128 + 64) := by
    simp [hrand]; omega
  refine ⟨by rw [hlen]; omega, List.take_append_of_le_length hle,
    List.drop_append_of_le_length hle⟩

private theorem bv8_clamp_lo (x : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 x &&& 1065151889656#64))) =
      x &&& 0xf8#8 :=
  bv8_forall_256
    (fun b => BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 b &&& 1065151889656#64))) = b &&& 0xf8#8)
    (by decide) x

private theorem bv8_clamp_hi (x : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
       BitVec.zeroExtend 64 x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      ((x &&& 0x7f#8) ||| 0x40#8) :=
  bv8_forall_256
    (fun b => BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
       BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      ((b &&& 0x7f#8) ||| 0x40#8))
    (by decide) x

private theorem clampScalarBytes_decomp {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    [bs.getD 0 0#8 &&& 0xf8#8] ++
    (((bs.drop 1).take 16).take 14) ++
    ((bs.drop 15).take 16) ++
    [(bs.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8] = clampScalarBytes bs := by
  rcases list_len32_expand hlen with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  rfl

private theorem xeddsaPrefixBytes_decomp :
    [0xfe#8] ++ leBytes64 (0xffffffffffffffff#64) ++ leBytes64 (0xffffffffffffffff#64) ++
    (leBytes64 (0xffffffffffffffff#64)).take 7 ++ leBytes64 (0xffffffffffffffff#64) =
      xeddsaPrefixBytes := by
  decide

private theorem xeddsaSaveArea_of_pairs (sp0 : BitVec 64) (rb0 : MachineRegs)
    (_hsp : 0x530 ≤ sp0.toNat) :
    (ptsTo (sp0 - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
     ptsTo ((sp0 - 0x60#64) + 0x10#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
     ptsTo ((sp0 - 0x60#64) + 0x20#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
     ptsTo ((sp0 - 0x60#64) + 0x30#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
     ptsTo ((sp0 - 0x60#64) + 0x40#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
     ptsTo ((sp0 - 0x60#64) + 0x50#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) =
    xeddsaSaveArea sp0 rb0 := by
  have hsplit (a x y : BitVec 64) :
      ptsTo a .full (leBytes64 x ++ leBytes64 y) = (ptsToU64 a .full x ∗ ptsToU64 (a + 8#64) .full y) := by
    rw [ptsTo_append (by simp)]
    rfl
  rw [hsplit, hsplit, hsplit, hsplit, hsplit, hsplit]
  have ha1 : (sp0 - 0x60#64) + 8#64 = sp0 - 0x58#64 := by bv_omega
  have ha2 : (sp0 - 0x60#64) + 0x10#64 = sp0 - 0x50#64 := by bv_omega
  have ha3 : (sp0 - 0x50#64) + 8#64 = sp0 - 0x48#64 := by bv_omega
  have ha4 : (sp0 - 0x60#64) + 0x20#64 = sp0 - 0x40#64 := by bv_omega
  have ha5 : (sp0 - 0x40#64) + 8#64 = sp0 - 0x38#64 := by bv_omega
  have ha6 : (sp0 - 0x60#64) + 0x30#64 = sp0 - 0x30#64 := by bv_omega
  have ha7 : (sp0 - 0x30#64) + 8#64 = sp0 - 0x28#64 := by bv_omega
  have ha8 : (sp0 - 0x60#64) + 0x40#64 = sp0 - 0x20#64 := by bv_omega
  have ha9 : (sp0 - 0x20#64) + 8#64 = sp0 - 0x18#64 := by bv_omega
  have ha10 : (sp0 - 0x60#64) + 0x50#64 = sp0 - 0x10#64 := by bv_omega
  have ha11 : (sp0 - 0x10#64) + 8#64 = sp0 - 0x08#64 := by bv_omega
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11]
  unfold xeddsaSaveArea
  sep_perm

private theorem orr64_w32_of_lt64 {n : Nat} (hn : n < 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) ||| 274877907008#64)) =
      BitVec.ofNat 64 (64 + n) := by
  have h : ∀ k : Fin 64,
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) ||| 274877907008#64)) =
        BitVec.ofNat 64 (64 + k.val) := by decide
  exact h ⟨n, hn⟩

private theorem trunc8_ofNat64 (n : Nat) :
    BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64)]

private theorem orr64_w8_of_lt64 {n : Nat} (_hn : n < 64) :
    BitVec.truncate 8 (BitVec.ofNat 64 (64 + n)) = BitVec.ofNat 8 (64 + n) :=
  trunc8_ofNat64 (64 + n)

private theorem and_ff_of_lt128 {n : Nat} (hn : n < 128) :
    BitVec.ofNat 64 n &&& 0xff#64 = BitVec.ofNat 64 n := by
  have h : ∀ k : Fin 128, BitVec.ofNat 64 k.val &&& 0xff#64 = BitVec.ofNat 64 k.val := by decide
  exact h ⟨n, hn⟩

private theorem and_align128_of_lt64 {n : Nat} (hn : n < 64) :
    BitVec.ofNat 64 n &&& 0x7fffffffffffff80#64 = 0#64 := by
  have h : ∀ k : Fin 64, BitVec.ofNat 64 k.val &&& 0x7fffffffffffff80#64 = 0#64 := by decide
  exact h ⟨n, hn⟩

private theorem zext64_ofNat8_lt128 {n : Nat} (hn : n < 128) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  have h : ∀ k : Fin 128, (BitVec.ofNat 8 k.val).zeroExtend 64 = BitVec.ofNat 64 k.val := by decide
  exact h ⟨n, hn⟩

private theorem zext32_ofNat8_toNat {n : Nat} (hn : n < 128) :
    ((BitVec.ofNat 8 n).zeroExtend 32).toNat = n := by
  have h : ∀ k : Fin 128, ((BitVec.ofNat 8 k.val).zeroExtend 32).toNat = k.val := by decide
  exact h ⟨n, hn⟩

private theorem readSlice_byte31_eq {bs : List (BitVec 8)} (h : bs.length = 32) :
    (Carbon.Pure.readSlice bs 31 1).getD 0 0#8 = bs.getD 31 0#8 := by
  unfold Carbon.Pure.readSlice
  rw [List.getD_eq_getElem?_getD, List.take_of_length_le (by simp [h]),
      List.getElem?_drop, Nat.add_zero, List.getD_eq_getElem?_getD]

private theorem reaches_intro_ctx_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx A R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (h : ctx ⊢ A) (hcont : Reaches onExit pc (ctx ∗ A ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  refine Reaches.mono_pre ?_ hcont
  have h1 : (ctx ∗ R) ⊢ ((ctx ∗ ctx) ∗ R) :=
    Entails.of_eq (congrArg (· ∗ R) (Carbon.pers_dup ctx))
  have h2 : ((ctx ∗ ctx) ∗ R) ⊢ ((ctx ∗ A) ∗ R) :=
    Carbon.sepConj_mono (Carbon.sepConj_mono Entails.rfl h) Entails.rfl
  exact Entails.trans h1 (Entails.trans h2 (Entails.of_eq (sepConj_assoc _ _ _)))

private theorem reaches_drop_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A R : SepProp} {post : BitVec 64 → SepProp}
    (heq : P = (A ∗ R)) (hcont : Reaches onExit pc R post) :
    Reaches onExit pc P post := by
  rw [heq]
  exact Reaches.mono_pre (Carbon.sepConj_elim_right A R) hcont

private theorem readSlice_byte0_eq {bs : List (BitVec 8)} (h : bs.length = 32) :
    (Carbon.Pure.readSlice bs 0 1).getD 0 0#8 = bs.getD 0 0#8 := by
  unfold Carbon.Pure.readSlice
  rcases bs with _ | ⟨b0, rest⟩
  · simp at h
  · rfl

/-! ## 2. Finalize Continuation (`+0x0234 → +0x028c`) -/

set_option maxHeartbeats 400000 in
private theorem xeddsa_finalize_234_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hhw_bit : (hwcapVal &&& 2228224#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    {dqSk dqMsg dqTape : Dfrac}
    {outResultPtr privKeyPtr msgPtr nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (hmsgLt : msg.length < 2 ^ 61)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64)
    (hsimd : Simd8Eq rb rb0)
    (hcont :
      let nowLen := min tape.length 64
      ∀ rbM : MachineRegs,
        XeddsaMidRegs pl sk msg outResultPtr msgPtr rb0 rbM →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff)
          (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x530#64) (stackNeed - 0x530) ∗
           xeddsaMidStack rb0.sp sk msg tape rb0 ∗
           ptsToUninit outResultPtr 24 ∗
           PrivateKeyAt privKeyPtr dqSk sk ∗
           ptsTo msgPtr dqMsg msg ∗
           ptsTo nextPtr dqTape (tape.take nowLen) ∗
           CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
           Sha512HwStorageInv pl ∗ R) post) :
    let sp := rb0.sp - 0x530#64
    let rand64 := (coinsDraw tape 64).1
    let fullData := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg ++ rand64
    let blockLen := fullData.length / 128
    let rem := fullData.drop (128 * blockLen)
    let st := (chunks128 blockLen (fullData.take (128 * blockLen))).foldl sha512CompressState sha512IV
    let nowLen := min tape.length 64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x234#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsTo sp .full xeddsaSavedIvBytes ∗
       ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
       ptsTo (sp + 0x060#64) .full rand64 ∗
       ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗
       ptsTo (sp + 0x160#64) .full (xeddsaCapA sk) ∗
       ptsTo (sp + 0x180#64) .full rem ∗
       ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
       ptsTo (sp + 0x1ff#64) .full [BitVec.ofNat 8 rem.length] ∗
       ptsTo (sp + 0x200#64) .full (sha512StateBytes st) ∗
       ptsTo (sp + 0x240#64) .full (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64) ∗
       ptsToUninit (sp + 0x250#64) 0x280 ∗
       xeddsaSaveArea rb0.sp rb0 ∗
       ptsToUninit outResultPtr 24 ∗
       PrivateKeyAt privKeyPtr dqSk sk ∗
       ptsTo msgPtr dqMsg msg ∗
       ptsTo nextPtr dqTape (tape.take nowLen) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
       Sha512HwStorageInv pl ∗ R) post := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v288 := hpl.ven_xeddsa_none (off := 0x0288)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  set rand64 := (coinsDraw tape 64).1
  have hrand_len : rand64.length = 64 := coinsDraw_fst_length tape 64
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 :=
    (clampScalarBytes_props sk.bytes.toList_length).1
  set fullData := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg ++ rand64
  have hfd_len : fullData.length = 128 + msg.length := by
    simp [fullData, xeddsaPrefixBytes_length, hcl_len, hrand_len]; omega
  set blockLen := fullData.length / 128
  set rem := fullData.drop (128 * blockLen)
  set st := (chunks128 blockLen (fullData.take (128 * blockLen))).foldl sha512CompressState sha512IV
  have hrem_lt : rem.length < 128 := by simp [rem, blockLen]; omega
  have hbl_lt : blockLen < 2 ^ 118 := by omega
  have hbl_div : blockLen / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
  have hrb : { rb with
      sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr,
      x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr,
      x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64,
      x24 := (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64 } = rb := by
    dsimp only [sp] at hsp_rb ⊢
    rw [← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx23, ← hx24]
  rw [← hrb]
  refine reaches_materialize_frame ((sp + 0x180#64) + BitVec.ofNat 64 rem.length)
    (127 - rem.length) (by sep_perm) fun bufPad hpad_len => ?_
  set buf128 := rem ++ bufPad ++ [BitVec.ofNat 8 rem.length]
  have hbuf128 : buf128.length = 128 := by simp [buf128, hpad_len]; omega
  have hst_len : (sha512StateBytes st).length = 64 := sha512StateBytes_length st
  have hcnt_len : (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64).length = 16 := rfl
  have hm_buf128 :
      (ptsTo (sp + 0x180#64) .full rem ∗
       ptsTo ((sp + 0x180#64) + BitVec.ofNat 64 rem.length) .full bufPad ∗
       ptsTo (sp + 0x1ff#64) .full [BitVec.ofNat 8 rem.length]) =
      ptsTo (sp + 0x180#64) .full buf128 := by
    have ha1ff : sp + 0x1ff#64 = (sp + 0x180#64) + 127#64 := by dsimp [sp]; bv_omega
    rw [ha1ff, ← sepConj_assoc,
        ptsTo_merge_at (sp + 0x180#64) .full rem bufPad rem.length rfl
          (by rw [hpad_len]; omega),
        ptsTo_merge_at (sp + 0x180#64) .full (rem ++ bufPad) _ 127
          (by simp [hpad_len]; omega) (by simp)]
  refine reaches_eq_frame hm_buf128 (by sep_perm) ?_
  -- Split [sp+0x250..sp+0x4d0) (0x280 = 640 B): 32 (r), 272 (0x270..0x380), 208 (0x380..0x450), 128 (0x450..0x4d0)
  split_uninit sp 592 32 608
  split_uninit sp 624 272 336
  split_uninit sp 896 16 320
  split_uninit sp 912 32 288
  split_uninit sp 944 32 256
  split_uninit sp 976 16 240
  split_uninit sp 992 32 208
  split_uninit sp 1024 16 192
  split_uninit sp 1040 16 176
  split_uninit sp 1056 16 160
  split_uninit sp 1072 16 144
  split_uninit sp 1088 16 128
  sym_block to 0x288
  -- Reassemble copied Sha512HasherAt at sp + 0x380
  have ha390 : sp + 0x390#64 = (sp + 0x380#64) + 0x10#64 := by dsimp [sp]; bv_omega
  have ha3b0 : sp + 0x3b0#64 = (sp + 0x380#64) + 0x30#64 := by dsimp [sp]; bv_omega
  have ha3d0 : sp + 0x3d0#64 = (sp + 0x380#64) + 0x50#64 := by dsimp [sp]; bv_omega
  have ha3e0 : sp + 0x3e0#64 = (sp + 0x380#64) + 0x60#64 := by dsimp [sp]; bv_omega
  have ha410 : sp + 0x410#64 = (sp + 0x400#64) + 0x10#64 := by dsimp [sp]; bv_omega
  have ha420 : sp + 0x420#64 = (sp + 0x400#64) + 0x20#64 := by dsimp [sp]; bv_omega
  have ha430 : sp + 0x430#64 = (sp + 0x400#64) + 0x30#64 := by dsimp [sp]; bv_omega
  rw [ha390, ha3b0, ha3d0, ha3e0, ha410, ha420, ha430]
  refine reaches_eq_frame (merge_buf128_copy (sp + 0x380#64) (by dsimp [sp]; bv_omega) hbuf128)
    (by sep_perm) ?_
  refine reaches_eq_frame (merge_st64_copy (sp + 0x400#64) (by dsimp [sp]; bv_omega)
    (sha512StateBytes_length st)) (by sep_perm) ?_
  -- Unpack buf128 at sp + 0x380 back into rem / uninit / pos
  have hsplit_buf380 :
      ptsTo (sp + 0x380#64) .full buf128 =
      (ptsTo (sp + 0x380#64) .full rem ∗
       ptsTo ((sp + 0x380#64) + BitVec.ofNat 64 rem.length) .full bufPad ∗
       ptsTo ((sp + 0x380#64) + 0x7f#64) .full [BitVec.ofNat 8 rem.length]) := by
    rw [← sepConj_assoc,
        ptsTo_merge_at (sp + 0x380#64) .full rem bufPad rem.length rfl
          (by rw [hpad_len]; omega),
        ptsTo_merge_at (sp + 0x380#64) .full (rem ++ bufPad) _ 127
          (by simp [hpad_len]; omega) (by simp)]
  refine reaches_eq_frame hsplit_buf380 (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq ((sp + 0x380#64) + BitVec.ofNat 64 rem.length)
    bufPad hpad_len) (by sep_perm) ?_
  -- Unpack blockLen 16B copy at sp + 0x440 into two ptsToU64
  rw [Carbon.Pure.leBytes128_append 0#64 (BitVec.ofNat 64 blockLen)]
  have hsplit_cnt440 :
      ptsTo (sp + 0x440#64) .full (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64) =
      (ptsToU64 ((sp + 0x380#64) + 0xc0#64) .full (BitVec.ofNat 64 blockLen) ∗
       ptsToU64 ((sp + 0x380#64) + 0xc8#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64))) := by
    rw [hbl_div]
    have ha440 : sp + 0x440#64 = (sp + 0x380#64) + 0xc0#64 := by dsimp [sp]; bv_omega
    have ha448 : ((sp + 0x380#64) + 0xc0#64) + 8#64 = (sp + 0x380#64) + 0xc8#64 := by
      dsimp [sp]; bv_omega
    rw [ha440, ptsTo_append (by simp), show (leBytes64 (BitVec.ofNat 64 blockLen)).length = 8 from rfl,
        ha448]
    rfl
  refine reaches_eq_frame hsplit_cnt440 (by sep_perm) ?_
  have hhasher_fold :
      (ptsTo (sp + 0x380#64) .full rem ∗
       ptsToUninit ((sp + 0x380#64) + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
       ptsTo ((sp + 0x380#64) + 0x7f#64) .full [BitVec.ofNat 8 rem.length] ∗
       ptsTo (sp + 0x400#64) .full (sha512StateBytes st) ∗
       ptsToU64 ((sp + 0x380#64) + 0xc0#64) .full (BitVec.ofNat 64 blockLen) ∗
       ptsToU64 ((sp + 0x380#64) + 0xc8#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64))) ⊢
      Sha512HasherAt (sp + 0x380#64) rem st blockLen := by
    have ha400 : sp + 0x400#64 = (sp + 0x380#64) + 0x80#64 := by dsimp [sp]; bv_omega
    unfold Sha512HasherAt ptsToU8
    rw [ha400]
    refine Carbon.pure_sepConj_intro_left ⟨by dsimp [sp]; bv_omega, hrem_lt, hbl_lt⟩ ?_
    sep_perm
  sep_rw [hhasher_fold]
  -- Call Scalar::from_hash::<Sha512>
  have h250_bnd : (sp + 0x250#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hfromHash := scalar_from_hash_sha512_atom_ok (onExit := onExit)
    hpl (sp + 0x250#64) (sp + 0x380#64) rem st blockLen
    (stackNeed := stackNeed - 0x530) (by omega) hctx hhw_bit hhwcap
  sym_call hfromHash
  have hsimd := step_simd hcs hsimd
  -- Demote rand64 ([sp+0x60..0xa0)) and old hasher1 ([sp+0x180..0x250)) to uninit
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x060#64) rand64 hrand_len) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x180#64) buf128 hbuf128) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x200#64) _ (sha512StateBytes_length st))
    (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x240#64)
    (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64) (n := 16) rfl) (by sep_perm) ?_
  merge_uninit sp 384 128 64
  merge_uninit sp 384 192 16
  merge_uninit sp 624 272 208
  merge_uninit sp 624 480 128
  -- Show scalarFromSha512State st rem blockLen = xeddsaNonceR sk msg tape
  have hr_eq : scalarFromSha512State st rem blockLen = xeddsaNonceR sk msg tape := by
    unfold scalarFromSha512State xeddsaNonceR
    have hlen_eq : blockLen * 128 + rem.length = fullData.length := by
      simp [rem, blockLen]; omega
    rw [hlen_eq]
    have hdig := sha512Streaming_eq_sha512DigestBytes fullData
    dsimp only at hdig ⊢
    dsimp only [st, rem, blockLen]
    rw [hdig]
  rw [hr_eq]
  have hx22_eq : (rb0.sp - 0x60#64) - 0x80#64 = rb0.sp - 0xe0#64 := by bv_omega
  have hmid_pc : pl.atomAddr xeddsaSignMultipartAtom.id + 0x28c#64 =
      pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff := rfl
  rw [hmid_pc]
  sym_bind_regs rbM
  refine Reaches.mono_pre ?_ (hcont rbM
    { sp_eq := rfl
      fp_eq := rfl
      x19_eq := rfl
      x20_eq := rfl
      x21_eq := rfl
      x22_eq := hx22_eq
      x23_eq := rfl
      x24_eq := rfl
      d8_eq := hsimd.1
      d9_eq := hsimd.2.1
      d10_eq := hsimd.2.2.1
      d11_eq := hsimd.2.2.2.1
      d12_eq := hsimd.2.2.2.2.1
      d13_eq := hsimd.2.2.2.2.2.1
      d14_eq := hsimd.2.2.2.2.2.2.1
      d15_eq := hsimd.2.2.2.2.2.2.2 })
  unfold xeddsaMidStack
  dsimp only [rbM, sp]
  exact Entails.of_eq (by sep_perm)

/-! ## 3. Shared `Z`-Append Overflow Continuation (`+0x01d0 → +0x028c`) -/

set_option maxHeartbeats 400000 in
private theorem xeddsa_appendZ_overflow_1d0_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hhw_bit : (hwcapVal &&& 2228224#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    {dqSk dqMsg dqTape : Dfrac}
    {outResultPtr privKeyPtr msgPtr nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (hmsgLt : msg.length < 2 ^ 61)
    (hpos_ge64 : 64 ≤ (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg).length % 128)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx8 : rb.x8 = BitVec.ofNat 64 ((xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg).length % 128))
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64)
    (hx25 : rb.x25 = (rb0.sp - 0x530#64) + 0x180#64)
    (hsimd : Simd8Eq rb rb0)
    (hcont :
      let nowLen := min tape.length 64
      ∀ rbM : MachineRegs,
        XeddsaMidRegs pl sk msg outResultPtr msgPtr rb0 rbM →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff)
          (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x530#64) (stackNeed - 0x530) ∗
           xeddsaMidStack rb0.sp sk msg tape rb0 ∗
           ptsToUninit outResultPtr 24 ∗
           PrivateKeyAt privKeyPtr dqSk sk ∗
           ptsTo msgPtr dqMsg msg ∗
           ptsTo nextPtr dqTape (tape.take nowLen) ∗
           CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
           Sha512HwStorageInv pl ∗ R) post) :
    let sp := rb0.sp - 0x530#64
    let rand64 := (coinsDraw tape 64).1
    let preZ := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
    let n0 := preZ.length / 128
    let pos := preZ.length % 128
    let rem0 := preZ.drop (128 * n0)
    let st0 := (chunks128 n0 (preZ.take (128 * n0))).foldl sha512CompressState sha512IV
    let nowLen := min tape.length 64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x1d0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsTo sp .full xeddsaSavedIvBytes ∗
       ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
       ptsTo (sp + 0x060#64) .full rand64 ∗
       ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗
       ptsTo (sp + 0x160#64) .full (xeddsaCapA sk) ∗
       ptsTo (sp + 0x180#64) .full rem0 ∗
       ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (127 - pos) ∗
       ptsTo (sp + 0x1ff#64) .full [BitVec.ofNat 8 pos] ∗
       ptsTo (sp + 0x200#64) .full (sha512StateBytes st0) ∗
       ptsTo (sp + 0x240#64) .full (leBytes64 (BitVec.ofNat 64 n0)) ∗
       ptsTo (sp + 0x248#64) .full (leBytes64 0#64) ∗
       ptsToUninit (sp + 0x250#64) 0x280 ∗
       xeddsaSaveArea rb0.sp rb0 ∗
       ptsToUninit outResultPtr 24 ∗
       PrivateKeyAt privKeyPtr dqSk sk ∗
       ptsTo msgPtr dqMsg msg ∗
       ptsTo nextPtr dqTape (tape.take nowLen) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
       Sha512HwStorageInv pl ∗ R) post := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v1f0 := hpl.ven_xeddsa_none (off := 0x01f0)
  have v218 := hpl.ven_xeddsa_none (off := 0x0218)
  have v230 := hpl.ven_xeddsa_none (off := 0x0230)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  set rand64 := (coinsDraw tape 64).1
  have hrand_len : rand64.length = 64 := coinsDraw_fst_length tape 64
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 :=
    (clampScalarBytes_props sk.bytes.toList_length).1
  set preZ := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
  have hpreZ_len : preZ.length = 64 + msg.length := by
    simp [preZ, xeddsaPrefixBytes_length, hcl_len]; omega
  set n0 := preZ.length / 128
  set pos := preZ.length % 128
  have hpos_lt : pos < 128 := Nat.mod_lt _ (by decide)
  set rem0 := preZ.drop (128 * n0)
  have hrem0_len : rem0.length = pos := by simp [rem0, n0, pos]; omega
  set st0 := (chunks128 n0 (preZ.take (128 * n0))).foldl sha512CompressState sha512IV
  have hrb : { rb with
      sp := sp, x29 := rb0.sp - 0x60#64, x8 := BitVec.ofNat 64 pos,
      x19 := outResultPtr, x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr,
      x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64,
      x24 := (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64,
      x25 := sp + 0x180#64 } = rb := by
    dsimp only [sp, pos, preZ] at hsp_rb hx8 hx25 ⊢
    rw [← hx25, ← hsp_rb, ← hfp_rb, ← hx8, ← hx19, ← hx20, ← hx21, ← hx23, ← hx24]
  rw [← hrb]
  -- Demote [sp+0x1ff] and merge with uninit tail into (128 - pos) bytes at (sp + 0x180) + pos
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x1ff#64) [BitVec.ofNat 8 pos] (n := 1) rfl)
    (by sep_perm) ?_
  have hm_tail :
      (ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (127 - pos) ∗
       ptsToUninit (sp + 0x1ff#64) 1) =
      ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (128 - pos) := by
    have ha1ff : sp + 0x1ff#64 =
        ((sp + 0x180#64) + BitVec.ofNat 64 pos) + BitVec.ofNat 64 (127 - pos) := by
      dsimp [sp]; bv_omega
    rw [ha1ff, ← ptsToUninit_add (by omega), show (127 - pos) + 1 = 128 - pos by omega]
  refine reaches_eq_frame hm_tail (by sep_perm) ?_
  -- Split rand64 at (128 - pos)
  have hrand_addr : (sp + 0x060#64) + BitVec.ofNat 64 (128 - pos) =
      sp + BitVec.ofNat 64 (96 + (128 - pos)) := by dsimp [sp]; bv_omega
  have hrand_split :
      ptsTo (sp + 0x060#64) .full rand64 =
      (ptsTo (sp + 0x060#64) .full (rand64.take (128 - pos)) ∗
       ptsTo (sp + BitVec.ofNat 64 (96 + (128 - pos))) .full (rand64.drop (128 - pos))) := by
    rw [← hrand_addr]
    exact ptsTo_split_k (sp + 0x060#64) .full rand64 (128 - pos) (by omega)
      (by rw [hrand_len]; dsimp [sp]; bv_omega)
  sep_rw [Entails.of_eq hrand_split]
  sym_block to 0x1f0
  have h128_sub : BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) - BitVec.ofNat 64 pos =
      BitVec.ofNat 64 (128 - pos) := by
    have hle : BitVec.ofNat 64 pos ≤ (128#64 : BitVec 64) := by
      rw [BitVec.le_def]; simp [BitVec.toNat_ofNat]; omega
    apply BitVec.eq_of_toNat_eq
    change (128#64 - BitVec.ofNat 64 pos).toNat = (BitVec.ofNat 64 (128 - pos)).toNat
    rw [BitVec.toNat_sub_of_le hle]; simp [BitVec.toNat_ofNat]; omega
  have hpos_sub64 : BitVec.ofNat 64 pos - 64#64 = BitVec.ofNat 64 (pos - 64) := by
    have hle : (64#64 : BitVec 64) ≤ BitVec.ofNat 64 pos := by
      rw [BitVec.le_def]; simp [BitVec.toNat_ofNat]; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hle]; simp [BitVec.toNat_ofNat]; omega
  have hx0_1f0 : sp + BitVec.ofNat 64 (384 + pos) = (sp + 0x180#64) + BitVec.ofNat 64 pos := by
    dsimp [sp]; bv_omega
  rw [h128_sub, hpos_sub64]
  have htoNat_fill : (BitVec.ofNat 64 (128 - pos)).toNat = 128 - pos := by
    simp [BitVec.toNat_ofNat]; omega
  have hfill_len : (rand64.take (128 - pos)).length = (BitVec.ofNat 64 (128 - pos)).toNat := by
    rw [htoNat_fill]; simp [hrand_len]; omega
  sep_rw [Entails.of_eq (show ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (128 - pos) =
    ptsToUninit (sp + BitVec.ofNat 64 (384 + pos)) (BitVec.ofNat 64 (128 - pos)).toNat by
    rw [htoNat_fill, hx0_1f0])]
  have hdst1_bnd : (sp + BitVec.ofNat 64 (384 + pos)).toNat +
      (BitVec.ofNat 64 (128 - pos)).toNat ≤ 2 ^ 64 := by
    rw [hx0_1f0, htoNat_fill]; dsimp [sp]; bv_omega
  have hsrc1_bnd : (sp + 0x060#64).toNat + (BitVec.ofNat 64 (128 - pos)).toNat ≤ 2 ^ 64 := by
    rw [htoNat_fill]; dsimp [sp]; bv_omega
  sym_call (memcpy_from_ctx hpl hctx .full (rand64.take (128 - pos)))
  have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨_⟩
  rw [hx0_1f0]
  -- Merge rem0 ++ rand64.take (128 - pos) into 128-byte block blk
  set blk := rem0 ++ rand64.take (128 - pos)
  have hblk_len : blk.length = 128 := by simp [blk, hrem0_len, hrand_len]; omega
  have hm_blk :
      (ptsTo (sp + 0x180#64) .full rem0 ∗
       ptsTo ((sp + 0x180#64) + BitVec.ofNat 64 pos) .full (rand64.take (128 - pos))) =
      ptsTo (sp + 0x180#64) .full blk :=
    ptsTo_merge_at (sp + 0x180#64) .full rem0 (rand64.take (128 - pos)) pos hrem0_len
      (by simp [hrand_len]; omega)
  refine reaches_eq_frame hm_blk (by sep_perm) ?_
  sym_block to 0x218
  have hcc : decide ((BitVec.ofNat 64 n0).toNat + 1 < 18446744073709551616) = true := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n0 < 2 ^ 64)]
    exact decide_eq_true (by omega)
  have hadd1 : BitVec.ofNat 64 n0 + 1#64 = BitVec.ofNat 64 (n0 + 1) := by
    rw [← BitVec.ofNat_add]
  rw [hcc, show (if true = true then (0#64 : BitVec 64) else 1#64) = 0#64 from rfl, hadd1]
  sep_rw [Entails.of_eq (show ptsTo (sp + 0x200#64) .full (sha512StateBytes st0) =
    sha512StateAt (sp + 0x200#64) .full st0 from rfl)]
  have hcompress := compress512_sym_ok (onExit := onExit)
    hpl.compress512 (ctx_compress512 hctx) hhw_bit hhwcap
    (sp + 0x200#64) (sp + 0x180#64) .full st0 blk 1
  sym_call hcompress
  have hsimd := step_simd hcs hsimd
  rw [chunks128_spec_eq (n := 1) (by omega), chunks128_one hblk_len, List.foldl_cons, List.foldl_nil]
  -- Demote blk at sp + 0x180 and split for remaining (pos - 64) bytes of Z
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x180#64) blk hblk_len) (by sep_perm) ?_
  have hsplit_128 :
      ptsToUninit (sp + 0x180#64) 128 =
      (ptsToUninit (sp + 0x180#64) (pos - 64) ∗
       ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 (pos - 64)) (127 - (pos - 64)) ∗
       ptsToUninit (sp + 0x1ff#64) 1) := by
    have ha1ff : sp + 0x1ff#64 = (sp + 0x180#64) + BitVec.ofNat 64 127 := by dsimp [sp]; bv_omega
    have h1 : ptsToUninit (sp + 0x180#64) 128 =
        (ptsToUninit (sp + 0x180#64) 127 ∗ ptsToUninit (sp + 0x1ff#64) 1) := by
      rw [ha1ff, show (128 : Nat) = 127 + 1 from rfl, ptsToUninit_add (by decide)]
    have h2 : ptsToUninit (sp + 0x180#64) 127 =
        (ptsToUninit (sp + 0x180#64) (pos - 64) ∗
         ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 (pos - 64)) (127 - (pos - 64))) := by
      conv_lhs => rw [show (127 : Nat) = (pos - 64) + (127 - (pos - 64)) by omega,
        ptsToUninit_add (by omega)]
    rw [h1, h2, sepConj_assoc]
  sep_rw [Entails.of_eq hsplit_128]
  sym_block to 0x230
  rw [and_align128_of_lt64 (by omega), BitVec.add_zero, trunc8_ofNat64]
  have htoNat_remZ : (BitVec.ofNat 64 (pos - 64)).toNat = pos - 64 := by
    simp [BitVec.toNat_ofNat]; omega
  have hremZ_len : (rand64.drop (128 - pos)).length = (BitVec.ofNat 64 (pos - 64)).toNat := by
    rw [htoNat_remZ]; simp [hrand_len]; omega
  sep_rw [Entails.of_eq (show ptsToUninit (sp + 0x180#64) (pos - 64) =
    ptsToUninit (sp + 0x180#64) (BitVec.ofNat 64 (pos - 64)).toNat by rw [htoNat_remZ])]
  have hdst2_bnd : (sp + 0x180#64).toNat + (BitVec.ofNat 64 (pos - 64)).toNat ≤ 2 ^ 64 := by
    rw [htoNat_remZ]; dsimp [sp]; bv_omega
  have hsrc2_bnd : (sp + BitVec.ofNat 64 (96 + (128 - pos))).toNat +
      (BitVec.ofNat 64 (pos - 64)).toNat ≤ 2 ^ 64 := by
    rw [← hrand_addr, htoNat_remZ]; dsimp [sp]; bv_omega
  sym_call (memcpy_from_ctx hpl hctx .full (rand64.drop (128 - pos)))
  have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨_⟩
  -- Remerge rand64 at sp + 0x60 and blockLen 16B at sp + 0x240
  refine reaches_eq_frame hrand_split.symm (by sep_perm) ?_
  have hm_cnt :
      (ptsTo (sp + 0x240#64) .full (leBytes64 (BitVec.ofNat 64 (n0 + 1))) ∗
       ptsTo (sp + 0x248#64) .full (leBytes64 0#64)) =
      ptsTo (sp + 0x240#64) .full (leBytes64 (BitVec.ofNat 64 (n0 + 1)) ++ leBytes64 0#64) := by
    have ha248 : sp + 0x248#64 = (sp + 0x240#64) + 8#64 := by dsimp [sp]; bv_omega
    rw [ha248, ptsTo_merge_at (sp + 0x240#64) .full _ _ 8 rfl (by simp)]
  refine reaches_eq_frame hm_cnt (by sep_perm) ?_
  -- Connect streaming state to fullData = preZ ++ rand64 and invoke xeddsa_finalize_234_ok
  obtain ⟨hdiv_eq, hdrop_eq, hst_eq⟩ := sha512_append64_overflow_eq (preZ := preZ) hrand_len hpos_ge64
  have hrem_eq_len : (preZ ++ rand64).drop (128 * (n0 + 1)) = rand64.drop (128 - pos) := hdrop_eq
  have hrem_len_val : ((preZ ++ rand64).drop (128 * ((preZ ++ rand64).length / 128))).length =
      pos - 64 := by
    rw [hdiv_eq, hrem_eq_len]; simp [hrand_len]; omega
  sym_bind_regs rbCur
  refine Reaches.mono_pre ?_ (xeddsa_finalize_234_ok hpl hctx hhw_bit hhwcap hstack hsp h1328
    hmsgLt (rb := rbCur) rfl rfl rfl rfl rfl rfl rfl (keep_simd hsimd) hcont)
  dsimp only [rbCur, sp, preZ, rand64, sha512StateAt] at *
  have hrem_drop_len : ((coinsDraw tape 64).1.drop (128 - pos)).length = pos - 64 := by
    rw [List.length_drop, coinsDraw_fst_length]; omega
  rw [hdiv_eq, hrem_eq_len, hst_eq, hrem_drop_len]
  exact Entails.of_eq (by sep_perm)

/-! ## 4. Multi-Block Message Streaming (`64 ≤ msg.length`, `+0x0120 → +0x028c`) -/

set_option maxHeartbeats 400000 in
private theorem xeddsa_msg_ge64_tail_18c_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hhw_bit : (hwcapVal &&& 2228224#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    {dqSk dqMsg dqTape : Dfrac}
    {outResultPtr privKeyPtr msgPtr nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (hmsgLt : msg.length < 2 ^ 61) (hmsg_ge64 : 64 ≤ msg.length)
    (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 ((msg.length - 64) % 128))
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64)
    (hx25 : rb.x25 = (rb0.sp - 0x530#64) + 0x180#64)
    (hx26 : rb.x26 = msgPtr + 0x40#64)
    (hx27 : rb.x27 = BitVec.ofNat 64 (128 * ((msg.length - 64) / 128)))
    (hsimd : Simd8Eq rb rb0)
    (hcont :
      let nowLen := min tape.length 64
      ∀ rbM : MachineRegs,
        XeddsaMidRegs pl sk msg outResultPtr msgPtr rb0 rbM →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff)
          (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x530#64) (stackNeed - 0x530) ∗
           xeddsaMidStack rb0.sp sk msg tape rb0 ∗
           ptsToUninit outResultPtr 24 ∗
           PrivateKeyAt privKeyPtr dqSk sk ∗
           ptsTo msgPtr dqMsg msg ∗
           ptsTo nextPtr dqTape (tape.take nowLen) ∗
           CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
           Sha512HwStorageInv pl ∗ R) post) :
    let sp := rb0.sp - 0x530#64
    let rand64 := (coinsDraw tape 64).1
    let preZ := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
    let nb := (msg.length - 64) / 128
    let stMid := (chunks128 (1 + nb) (preZ.take (128 * (1 + nb)))).foldl sha512CompressState sha512IV
    let nowLen := min tape.length 64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x18c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsTo sp .full xeddsaSavedIvBytes ∗
       ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
       ptsTo (sp + 0x060#64) .full rand64 ∗
       ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗
       ptsTo (sp + 0x160#64) .full (xeddsaCapA sk) ∗
       ptsToUninit (sp + 0x180#64) 127 ∗
       ptsTo (sp + 0x1ff#64) .full [0#8] ∗
       ptsTo (sp + 0x200#64) .full (sha512StateBytes stMid) ∗
       ptsTo (sp + 0x240#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb))) ∗
       ptsTo (sp + 0x248#64) .full (leBytes64 0#64) ∗
       ptsToUninit (sp + 0x250#64) 0x280 ∗
       xeddsaSaveArea rb0.sp rb0 ∗
       ptsToUninit outResultPtr 24 ∗
       PrivateKeyAt privKeyPtr dqSk sk ∗
       ptsTo msgPtr dqMsg (msg.take 64) ∗
       ptsTo (msgPtr + 0x40#64) dqMsg (msg.drop 64) ∗
       ptsTo nextPtr dqTape (tape.take nowLen) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
       Sha512HwStorageInv pl ∗ R) post := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v1a0 := hpl.ven_xeddsa_none (off := 0x01a0)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  set rand64 := (coinsDraw tape 64).1
  have hrand_len : rand64.length = 64 := coinsDraw_fst_length tape 64
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 :=
    (clampScalarBytes_props sk.bytes.toList_length).1
  set preZ := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
  have hpreZ_len : preZ.length = 64 + msg.length := by
    simp [preZ, xeddsaPrefixBytes_length, hcl_len]; omega
  set nb := (msg.length - 64) / 128
  set pos := (msg.length - 64) % 128
  have hpos_lt : pos < 128 := Nat.mod_lt _ (by decide)
  have hn0_eq : preZ.length / 128 = 1 + nb := by omega
  have hpos_eq : preZ.length % 128 = pos := by omega
  set rest := msg.drop 64
  have hrest_len : rest.length = msg.length - 64 := by simp [rest]
  set rem0 := rest.drop (128 * nb)
  have hrem0_len : rem0.length = pos := by simp [rem0, hrest_len, nb, pos]; omega
  have hrem0_eq_preZ : rem0 = preZ.drop (128 * (1 + nb)) := by
    obtain ⟨hn_eq, _, hdr⟩ := sha512Stream0_ge64_eq xeddsaPrefixBytes_length hcl_len hmsg_ge64 sha512IV
    rw [hn_eq] at hdr
    simpa [rem0, rest, preZ, nb] using hdr
  have hrb : { rb with
      sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr,
      x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr,
      x22 := BitVec.ofNat 64 pos,
      x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64,
      x24 := (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64,
      x25 := sp + 0x180#64, x26 := msgPtr + 0x40#64,
      x27 := BitVec.ofNat 64 (128 * nb) } = rb := by
    dsimp only [sp, nb, pos] at hsp_rb hx22 hx25 hx27 ⊢
    rw [← hx25, ← hx26, ← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23, ← hx24, ← hx27]
  rw [← hrb]
  -- Demote [sp+0x1ff] and split [sp+0x180..0x1ff) at pos
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x1ff#64) [0#8] (n := 1) rfl) (by sep_perm) ?_
  have hsp180_split :
      ptsToUninit (sp + 0x180#64) 127 =
      (ptsToUninit (sp + 0x180#64) pos ∗
       ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (127 - pos)) := by
    conv_lhs => rw [show (127 : Nat) = pos + (127 - pos) by omega,
      ptsToUninit_add (addr := sp + 0x180#64) (m := pos) (n := 127 - pos) (by omega)]
  sep_rw [Entails.of_eq hsp180_split]
  have hrest_addr : (msgPtr + 0x40#64) + BitVec.ofNat 64 (128 * nb) =
      msgPtr + BitVec.ofNat 64 (64 + 128 * nb) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrest_split :
      ptsTo (msgPtr + 0x40#64) dqMsg rest =
      (ptsTo (msgPtr + 0x40#64) dqMsg (rest.take (128 * nb)) ∗
       ptsTo (msgPtr + BitVec.ofNat 64 (64 + 128 * nb)) dqMsg rem0) := by
    rw [← hrest_addr]
    exact ptsTo_split_k (msgPtr + 0x40#64) dqMsg rest (128 * nb) (by omega)
      (by rw [hrest_len]; bv_omega)
  sep_rw [Entails.of_eq hrest_split]
  sym_block to 0x1a0
  rw [trunc8_ofNat64]
  have htoNat_pos : (BitVec.ofNat 64 pos).toNat = pos := by simp [BitVec.toNat_ofNat]; omega
  sep_rw [Entails.of_eq (show ptsToUninit (sp + 0x180#64) pos =
    ptsToUninit (sp + 0x180#64) (BitVec.ofNat 64 pos).toNat by rw [htoNat_pos])]
  have h180_pos_bnd : (sp + 0x180#64).toNat + (BitVec.ofNat 64 pos).toNat ≤ 2 ^ 64 := by
    rw [htoNat_pos]; dsimp [sp]; bv_omega
  have hsrc_pos_bnd : (msgPtr + BitVec.ofNat 64 (64 + 128 * nb)).toNat +
      (BitVec.ofNat 64 pos).toNat ≤ 2 ^ 64 := by
    rw [htoNat_pos]; bv_omega
  sym_call (memcpy_from_ctx hpl hctx dqMsg rem0)
  have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨_⟩
  -- Remerge msgPtr
  refine reaches_eq_frame hrest_split.symm (by sep_perm) ?_
  refine reaches_eq_frame (ptsTo_split_k msgPtr dqMsg msg 64 hmsg_ge64 hmsgBnd).symm (by sep_perm) ?_
  sym_block to 0x1ac
  rw [zext64_ofNat8_lt128 hpos_lt]
  sym_branch hbr_pos
  · -- pos ≥ 64 (b.hi taken -> +0x1d0)
    have hpos_ge64 : 64 ≤ pos := by
      rw [decide_eq_true_iff, BitVec.lt_def] at hbr_pos
      change 63 < ((BitVec.ofNat 8 pos).zeroExtend 32).toNat at hbr_pos
      rw [zext32_ofNat8_toNat hpos_lt] at hbr_pos
      omega
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_appendZ_overflow_1d0_ok hpl hctx hhw_bit hhwcap hstack hsp h1328
      hmsgLt (by rw [hpos_eq]; exact hpos_ge64) (rb := rbCur) rfl rfl
      (by dsimp [rbCur]; rw [hpos_eq]) rfl rfl rfl rfl rfl rfl (keep_simd hsimd) hcont)
    dsimp only [rbCur, sp, preZ, rand64] at *
    rw [hn0_eq, hpos_eq, ← hrem0_eq_preZ]
    exact Entails.of_eq (by sep_perm)
  · -- pos ≤ 63 (fallthrough +0x1b0..+0x1cc -> +0x234)
    have hpos_lt64 : pos < 64 := by
      rw [decide_eq_false_iff_not, BitVec.lt_def] at hbr_pos
      change ¬ (63 < ((BitVec.ofNat 8 pos).zeroExtend 32).toNat) at hbr_pos
      rw [zext32_ofNat8_toNat hpos_lt] at hbr_pos
      omega
    -- Split uninit tail (127 - pos) into 32 + 32 + (63 - pos)
    have ha_pos : sp + BitVec.ofNat 64 (384 + pos) = (sp + 0x180#64) + BitVec.ofNat 64 pos := by
      dsimp [sp]; bv_omega
    have ha_pos32 : sp + BitVec.ofNat 64 (384 + pos + 32) =
        (sp + BitVec.ofNat 64 (384 + pos)) + 0x20#64 := by
      dsimp [sp]; bv_omega
    have hsplit_z :
        ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (127 - pos) =
        (ptsToUninit (sp + BitVec.ofNat 64 (384 + pos)) 32 ∗
         ptsToUninit (sp + BitVec.ofNat 64 (384 + pos + 32)) 32 ∗
         ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 (64 + pos)) (127 - (64 + pos))) := by
      have ha64 : ((sp + 0x180#64) + BitVec.ofNat 64 pos) + 0x20#64 + 0x20#64 =
          (sp + 0x180#64) + BitVec.ofNat 64 (64 + pos) := by dsimp [sp]; bv_omega
      conv_lhs => rw [show (127 - pos : Nat) = 32 + (32 + (127 - (64 + pos))) by omega,
        ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
      rw [ha64, ha_pos32, ha_pos]
    sep_rw [Entails.of_eq hsplit_z]
    refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x1ff#64) [BitVec.ofNat 8 pos] (n := 1) rfl)
      (by sep_perm) ?_
    sym_block to 0x1cc
    sym_step
    rw [ha_pos32, ha_pos, readSlice_32_pair 0 (by omega), readSlice_32_pair 32 (by omega),
        orr64_w32_of_lt64 hpos_lt64, orr64_w8_of_lt64 hpos_lt64]
    -- Merge rem0 ++ rand64[0..32) ++ rand64[32..64) into rem0 ++ rand64
    have hm_remZ :
        (ptsTo (sp + 0x180#64) .full rem0 ∗
         ptsTo ((sp + 0x180#64) + BitVec.ofNat 64 pos) .full ((rand64.drop 0).take 32) ∗
         ptsTo (((sp + 0x180#64) + BitVec.ofNat 64 pos) + 0x20#64) .full ((rand64.drop 32).take 32)) =
        ptsTo (sp + 0x180#64) .full (rem0 ++ rand64) := by
      have hrand_cat : (rand64.drop 0).take 32 ++ (rand64.drop 32).take 32 = rand64 := by
        rw [List.drop_zero, List.take_of_length_le (by simp [hrand_len] : (rand64.drop 32).length ≤ 32),
            List.take_append_drop]
      rw [← sepConj_assoc]
      have h1 : (ptsTo ((sp + 0x180#64) + BitVec.ofNat 64 pos) .full ((rand64.drop 0).take 32) ∗
          ptsTo (((sp + 0x180#64) + BitVec.ofNat 64 pos) + 0x20#64) .full ((rand64.drop 32).take 32)) =
          ptsTo ((sp + 0x180#64) + BitVec.ofNat 64 pos) .full rand64 := by
        rw [ptsTo_merge_at _ .full _ _ 32 (by simp [hrand_len]) (by simp [hrand_len]), hrand_cat]
      rw [sepConj_assoc, h1, ptsTo_merge_at (sp + 0x180#64) .full rem0 rand64 pos hrem0_len
        (by rw [hrand_len]; omega)]
    refine reaches_eq_frame hm_remZ (by sep_perm) ?_
    have hm_cnt :
        (ptsTo (sp + 0x240#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb))) ∗
         ptsTo (sp + 0x248#64) .full (leBytes64 0#64)) =
        ptsTo (sp + 0x240#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb)) ++ leBytes64 0#64) := by
      have ha248 : sp + 0x248#64 = (sp + 0x240#64) + 8#64 := by dsimp [sp]; bv_omega
      rw [ha248, ptsTo_merge_at (sp + 0x240#64) .full _ _ 8 rfl (by simp)]
    refine reaches_eq_frame hm_cnt (by sep_perm) ?_
    obtain ⟨hdiv_eq, htake_eq, hdrop_eq⟩ := sha512_append64_no_overflow_eq (preZ := preZ) hrand_len
      (by rw [hpos_eq]; exact hpos_lt64)
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_finalize_234_ok hpl hctx hhw_bit hhwcap hstack hsp h1328
      hmsgLt (rb := rbCur) rfl rfl rfl rfl rfl rfl rfl (keep_simd hsimd) hcont)
    dsimp only [rbCur, sp, preZ, rand64] at *
    rw [hdiv_eq, htake_eq, hdrop_eq, hn0_eq, ← hrem0_eq_preZ,
        show (rem0 ++ (coinsDraw tape 64).1).length = 64 + pos by
          simp [hrem0_len, coinsDraw_fst_length]; omega]
    exact Entails.of_eq (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem xeddsa_msg_ge64_120_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hhw_bit : (hwcapVal &&& 2228224#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp))
    {dqSk dqMsg dqTape : Dfrac}
    {outResultPtr privKeyPtr msgPtr nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat)
    (hmsgLt : msg.length < 2 ^ 61) (hmsg_ge64 : 64 ≤ msg.length)
    (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64)
    (hx25 : rb.x25 = (rb0.sp - 0x530#64) + 0x180#64)
    (hsimd : Simd8Eq rb rb0)
    (hcont :
      let nowLen := min tape.length 64
      ∀ rbM : MachineRegs,
        XeddsaMidRegs pl sk msg outResultPtr msgPtr rb0 rbM →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff)
          (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x530#64) (stackNeed - 0x530) ∗
           xeddsaMidStack rb0.sp sk msg tape rb0 ∗
           ptsToUninit outResultPtr 24 ∗
           PrivateKeyAt privKeyPtr dqSk sk ∗
           ptsTo msgPtr dqMsg msg ∗
           ptsTo nextPtr dqTape (tape.take nowLen) ∗
           CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
           Sha512HwStorageInv pl ∗ R) post) :
    let sp := rb0.sp - 0x530#64
    let rand64 := (coinsDraw tape 64).1
    let nowLen := min tape.length 64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x120#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsTo sp .full xeddsaSavedIvBytes ∗
       ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
       ptsTo (sp + 0x060#64) .full rand64 ∗
       ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗
       ptsTo (sp + 0x160#64) .full (xeddsaCapA sk) ∗
       ptsTo (sp + 0x180#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗
       ptsToUninit (sp + 0x1c0#64) 64 ∗
       ptsTo (sp + 0x200#64) .full (sha512StateBytes sha512IV) ∗
       ptsTo (sp + 0x240#64) .full (leBytes64 0#64) ∗
       ptsTo (sp + 0x248#64) .full (leBytes64 0#64) ∗
       ptsToUninit (sp + 0x250#64) 0x280 ∗
       xeddsaSaveArea rb0.sp rb0 ∗
       ptsToUninit outResultPtr 24 ∗
       PrivateKeyAt privKeyPtr dqSk sk ∗
       ptsTo msgPtr dqMsg msg ∗
       ptsTo nextPtr dqTape (tape.take nowLen) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗
       Sha512HwStorageInv pl ∗ R) post := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v14c := hpl.ven_xeddsa_none (off := 0x014c)
  have v188 := hpl.ven_xeddsa_none (off := 0x0188)
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  set rand64 := (coinsDraw tape 64).1
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 :=
    (clampScalarBytes_props sk.bytes.toList_length).1
  have hrb : { rb with
      sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr,
      x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr,
      x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64,
      x24 := (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64,
      x25 := sp + 0x180#64 } = rb := by
    dsimp only [sp] at hsp_rb hx25 ⊢
    rw [← hx25, ← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx23, ← hx24]
  rw [← hrb]
  sep_rw [Entails.of_eq (ptsTo_split_k msgPtr dqMsg msg 64 hmsg_ge64 hmsgBnd)]
  have htake64_len : (msg.take 64).length = 64 := by simp; omega
  split_uninit sp 448 32 32
  sym_block to 0x14c
  rw [readSlice_32_pair 0 (by omega), readSlice_32_pair 32 (by omega),
      show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  set blk0 := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg.take 64
  have hblk0_len : blk0.length = 128 := by simp [blk0, xeddsaPrefixBytes_length, hcl_len, htake64_len]
  have hm_blk0 :
      (ptsTo (sp + 0x180#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗
       ptsTo (sp + 0x1c0#64) .full (((msg.take 64).drop 0).take 32) ∗
       ptsTo (sp + 0x1e0#64) .full (((msg.take 64).drop 32).take 32)) =
      ptsTo (sp + 0x180#64) .full blk0 := by
    have hm64 : ((msg.take 64).drop 0).take 32 ++ ((msg.take 64).drop 32).take 32 = msg.take 64 := by
      rw [List.drop_zero, List.take_of_length_le (by simp [htake64_len] : ((msg.take 64).drop 32).length ≤ 32),
          List.take_append_drop]
    have ha1e0 : sp + 0x1e0#64 = (sp + 0x1c0#64) + 32#64 := by dsimp [sp]; bv_omega
    have ha1c0 : sp + 0x1c0#64 = (sp + 0x180#64) + 64#64 := by dsimp [sp]; bv_omega
    rw [ha1e0, ptsTo_merge_at (sp + 0x1c0#64) .full _ _ 32 (by simp [htake64_len])
        (by simp [htake64_len]), hm64, ha1c0,
        ptsTo_merge_at (sp + 0x180#64) .full _ _ 64 (by simp [xeddsaPrefixBytes_length, hcl_len])
          (by rw [htake64_len]; decide)]
  refine reaches_eq_frame hm_blk0 (by sep_perm) ?_
  sep_rw [Entails.of_eq (show ptsTo (sp + 0x200#64) .full (sha512StateBytes sha512IV) =
    sha512StateAt (sp + 0x200#64) .full sha512IV from rfl)]
  have hcompress1 := compress512_sym_ok (onExit := onExit)
    hpl.compress512 (ctx_compress512 hctx) hhw_bit hhwcap
    (sp + 0x200#64) (sp + 0x180#64) .full sha512IV blk0 1
  sym_call hcompress1
  have hsimd := step_simd hcs hsimd
  rw [chunks128_spec_eq (n := 1) (by omega), chunks128_one hblk0_len, List.foldl_cons, List.foldl_nil]
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x180#64) blk0 hblk0_len) (by sep_perm) ?_
  split_uninit sp 384 127 1
  have hsub64 : BitVec.ofNat 64 msg.length - 64#64 = BitVec.ofNat 64 (msg.length - 64) := by
    have hle64 : (64#64 : BitVec 64) ≤ BitVec.ofNat 64 msg.length := by
      rw [BitVec.le_def]; simp [BitVec.toNat_ofNat]; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hle64]; simp [BitVec.toNat_ofNat]; omega
  sym_block to 0x164
  rw [hsub64, bv_lsr7_eq (by omega), bv_and_align128_eq (by omega), bv_and_mod128_eq (by omega),
      show BitVec.truncate 8 0#64 = 0#8 from rfl]
  set nb := (msg.length - 64) / 128
  obtain ⟨hn0_eq, hfold_eq, _⟩ := sha512Stream0_ge64_eq xeddsaPrefixBytes_length hcl_len hmsg_ge64 sha512IV
  sym_branch hbr_nb
  · -- nb = 0
    have hnb0 : nb = 0 := by
      rw [beq_iff_eq] at hbr_nb
      have h := congrArg BitVec.toNat hbr_nb
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64)] at h
      exact h
    have hnb0' : (msg.length - 64) / 128 = 0 := hnb0
    have hst0_eq :
        sha512CompressState sha512IV blk0 =
        (chunks128 (1 + (msg.length - 64) / 128)
          ((xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg).take
            (128 * (1 + (msg.length - 64) / 128)))).foldl sha512CompressState sha512IV := by
      rw [← hn0_eq, ← hfold_eq, hnb0', chunks128_zero, List.foldl_nil]
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_msg_ge64_tail_18c_ok hpl hctx hhw_bit hhwcap hstack hsp h1328
      hmsgLt hmsg_ge64 hmsgBnd (rb := rbCur) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (keep_simd hsimd) hcont)
    dsimp only [rbCur, sp, rand64, sha512StateAt] at *
    rw [hst0_eq, hnb0', show BitVec.ofNat 64 (1 + 0) = 1#64 from rfl]
    exact Entails.of_eq (by sep_perm)
  · -- 1 ≤ nb
    have hnb_pos : 1 ≤ nb := by
      rw [beq_eq_false_iff_ne] at hbr_nb
      exact Nat.pos_of_ne_zero fun h0 => hbr_nb (by rw [h0])
    have hmid_split :
        ptsTo (msgPtr + 0x40#64) dqMsg (msg.drop 64) =
        (ptsTo (msgPtr + 0x40#64) dqMsg ((msg.drop 64).take (128 * nb)) ∗
         ptsTo ((msgPtr + 0x40#64) + BitVec.ofNat 64 (128 * nb)) dqMsg ((msg.drop 64).drop (128 * nb))) :=
      ptsTo_split_k (msgPtr + 0x40#64) dqMsg (msg.drop 64) (128 * nb)
        (by simp; omega) (by simp; bv_omega)
    sep_rw [Entails.of_eq hmid_split]
    sym_block to 0x188
    have hcc : decide (1 + (BitVec.ofNat 64 nb).toNat < 18446744073709551616) = true := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64)]
      exact decide_eq_true (by omega)
    have hadd1 : 1#64 + BitVec.ofNat 64 nb = BitVec.ofNat 64 (1 + nb) := by
      rw [← BitVec.ofNat_add]
    rw [hcc, show (if true = true then (0#64 : BitVec 64) else 1#64) = 0#64 from rfl, hadd1]
    have hmid_len : ((msg.drop 64).take (128 * nb)).length = 128 * nb := by simp; omega
    have hcompress2 := compress512_sym_ok (onExit := onExit)
      hpl.compress512 (ctx_compress512 hctx) hhw_bit hhwcap
      (sp + 0x200#64) (msgPtr + 0x40#64) dqMsg
      (sha512CompressState sha512IV blk0) ((msg.drop 64).take (128 * nb)) nb
    sym_call hcompress2
    have hsimd := step_simd hcs hsimd
    rw [chunks128_spec_eq (n := nb) hmid_len]
    refine reaches_eq_frame hmid_split.symm (by sep_perm) ?_
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_msg_ge64_tail_18c_ok hpl hctx hhw_bit hhwcap hstack hsp h1328
      hmsgLt hmsg_ge64 hmsgBnd (rb := rbCur) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (keep_simd hsimd) hcont)
    dsimp only [rbCur, sp, rand64, sha512StateAt, blk0] at *
    rw [← hn0_eq, ← hfold_eq]
    exact Entails.of_eq (by sep_perm)

/-! ## 5. Top-Level First-Half Proof (`+0x0000 → +0x028c`) -/

set_option maxHeartbeats 400000 in
/-- Discharges `XeddsaHash1Spec` (`+0x0000 → +0x028c`): prologue, clamping `sk`,
`Coins::fill_bytes` (64 B), `a`, `A = [a]B`, and Hash 1 yielding `r`. -/
theorem xeddsa_sign_hash1_ok : XeddsaHash1Spec := by
  refine ⟨fun {onExit pl ctx _ hwcapVal} hpl hctx hhw_bit hhwcap
      {dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed rb0 R post}
      hstack hsp hx0 hx1 hx2 hx3 hx4 _houtBnd hmsgLt hmsgBnd hcont => ?_⟩
  have hcode : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl := ctx_code_xeddsa hctx
  have v078 := hpl.ven_xeddsa_none (off := 0x0078)
  have v084 := hpl.ven_xeddsa_none (off := 0x0084)
  have v098 := hpl.ven_xeddsa_none (off := 0x0098)
  have v0a4 := hpl.ven_xeddsa_none (off := 0x00a4)
  have v10c := hpl.ven_xeddsa_none (off := 0x010c)
  have hcurve := curve25519_holds hpl.curve25519
  have hctx_curve := ctx_curve25519 hctx
  have hctx_ed : ctx ⊢ EdwardsLoadedCtx pl := Entails.trans hctx_curve (curve25519LoadedCtx_edwards pl)
  have hctx_coins := ctx_coins hctx
  have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 :=
    (clampScalarBytes_props hsk_len).1
  unfold PrivateKeyAt
  sym_open_inv as ⟨hprivBnd⟩
  have hrb0 : { rb0 with
      x0 := outResultPtr, x1 := privKeyPtr, x2 := msgPtr,
      x3 := BitVec.ofNat 64 msg.length, x4 := coinsPtr } = rb0 := by
    rw [← hx0, ← hx1, ← hx2, ← hx3, ← hx4]
  rw [← hrb0]
  sym_stack_alloc 0x530
  have h1328 : 0x530 ≤ rb0.sp.toNat := by omega
  have hsp_lt := rb0.sp.isLt
  set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hsp_al96 : (rb0.sp - 0x60#64).toNat % 16 = 0 := by bv_omega
  have hsimd := simd8_init rb0
  -- Split [sp .. sp + 0x530) into initial regions
  have h0_eq : sp = sp + 0#64 := (BitVec.add_zero sp).symm
  sep_rw [Entails.of_eq (show ptsToUninit sp 0x530 = ptsToUninit (sp + 0#64) 1328 by rw [← h0_eq])]
  split_uninit sp 0 8 1320
  split_uninit sp 8 56 1264
  split_uninit sp 64 1 1263
  split_uninit sp 65 16 1247
  split_uninit sp 81 14 1233
  split_uninit sp 95 1 1232
  split_uninit sp 96 32 1200
  split_uninit sp 128 32 1168
  split_uninit sp 160 32 1136
  split_uninit sp 192 160 976
  split_uninit sp 352 32 944
  split_uninit sp 384 208 736
  split_uninit sp 592 640 96
  split_uninit sp 1232 16 80
  split_uninit sp 1248 16 64
  split_uninit sp 1264 16 48
  split_uninit sp 1280 16 32
  split_uninit sp 1296 16 16
  rw [← h0_eq]
  -- Rewrite save area addresses to (rb0.sp - 0x60) + k for prologue stps
  have hsa0 : sp + 1232#64 = rb0.sp - 0x60#64 := by dsimp [sp]; bv_omega
  have hsa16 : sp + 1248#64 = (rb0.sp - 0x60#64) + 0x10#64 := by dsimp [sp]; bv_omega
  have hsa32 : sp + 1264#64 = (rb0.sp - 0x60#64) + 0x20#64 := by dsimp [sp]; bv_omega
  have hsa48 : sp + 1280#64 = (rb0.sp - 0x60#64) + 0x30#64 := by dsimp [sp]; bv_omega
  have hsa64 : sp + 1296#64 = (rb0.sp - 0x60#64) + 0x40#64 := by dsimp [sp]; bv_omega
  have hsa80 : sp + 1312#64 = (rb0.sp - 0x60#64) + 0x50#64 := by dsimp [sp]; bv_omega
  rw [hsa0, hsa16, hsa32, hsa48, hsa64, hsa80]
  -- Prologue: +0x0000 .. +0x0020
  sym_block to 0x20
  have hsp_sub : (rb0.sp - 0x60#64) - 0x4d0#64 = sp := by dsimp [sp]; bv_omega
  rw [hsp_sub]
  refine reaches_eq_frame (xeddsaSaveArea_of_pairs rb0.sp rb0 h1328) (by sep_perm) ?_
  -- Stack probe & first part of clamping: +0x0020 .. +0x0060
  sym_block to 0x60
  rw [readSlice_16 1 (by omega)]
  -- Resolve overlap at [sp+0x4f..sp+0x51) before stur q1, [sp, #0x4f]
  have hsk1_split :
      ptsTo (sp + 65#64) .full ((sk.bytes.toList.drop 1).take 16) =
      (ptsTo (sp + 65#64) .full (((sk.bytes.toList.drop 1).take 16).take 14) ∗
       ptsTo (sp + 79#64) .full (((sk.bytes.toList.drop 1).take 16).drop 14)) := by
    have ha79 : (sp + 65#64) + 14#64 = sp + 79#64 := by dsimp [sp]; bv_omega
    rw [← ha79]
    exact ptsTo_split_k (sp + 65#64) .full ((sk.bytes.toList.drop 1).take 16) 14
      (by simp [hsk_len]) (by simp [hsk_len]; dsimp [sp]; bv_omega)
  sep_rw [Entails.of_eq hsk1_split]
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 79#64)
    (((sk.bytes.toList.drop 1).take 16).drop 14) (n := 2) (by simp [hsk_len])) (by sep_perm) ?_
  merge_uninit sp 79 2 14
  -- Second part of clamping & zeroing Z: +0x0060 .. +0x0078
  sym_block to 0x78
  rw [readSlice_16 15 (by omega), readSlice_byte0_eq hsk_len, readSlice_byte31_eq hsk_len,
      bv8_clamp_lo, bv8_clamp_hi]
  -- Merge [sp+0x40..sp+0x60) into clampScalarBytes sk.bytes.toList
  have hm_clamp :
      (ptsTo (sp + 64#64) .full [sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ∗
       ptsTo (sp + 65#64) .full (((sk.bytes.toList.drop 1).take 16).take 14) ∗
       ptsTo (sp + 79#64) .full ((sk.bytes.toList.drop 15).take 16) ∗
       ptsTo (sp + 95#64) .full [((sk.bytes.toList.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8]) =
      ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) := by
    have ha65 : sp + 65#64 = (sp + 64#64) + 1#64 := by dsimp [sp]; bv_omega
    have ha79 : sp + 79#64 = (sp + 64#64) + 15#64 := by dsimp [sp]; bv_omega
    have ha95 : sp + 95#64 = (sp + 64#64) + 31#64 := by dsimp [sp]; bv_omega
    rw [ha65, ha79, ha95, ← sepConj_assoc, ← sepConj_assoc,
        ptsTo_merge_at (sp + 64#64) .full _ _ 1 rfl (by simp [hsk_len]),
        ptsTo_merge_at (sp + 64#64) .full _ _ 15 (by simp [hsk_len]) (by simp [hsk_len]),
        ptsTo_merge_at (sp + 64#64) .full _ _ 31 (by simp [hsk_len]) (by simp),
        clampScalarBytes_decomp hsk_len]
  refine reaches_eq_frame hm_clamp (by sep_perm) ?_
  -- Demote stack probe [sp..sp+8) and merge into ptsToUninit sp 64
  refine reaches_bupd_frame (ptsTo_demote_eq sp (leBytes64 0#64) (n := 8) rfl) (by sep_perm) ?_
  sep_rw [Entails.of_eq (show ptsToUninit sp 8 = ptsToUninit (sp + 0#64) 8 by rw [← h0_eq])]
  merge_uninit sp 0 8 56
  rw [← h0_eq]
  -- Demote zeroed [sp+0x60..sp+0xa0) and merge into ptsToUninit (sp + 0x60) 64
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 96#64) _
    (show (leBytes128 0#128 ++ leBytes128 0#128).length = 32 from rfl)) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 128#64) _
    (show (leBytes128 0#128 ++ leBytes128 0#128).length = 32 from rfl)) (by sep_perm) ?_
  merge_uninit sp 96 32 32
  -- Call 1: Coins::fill_bytes (64 B) at +0x0078
  have h60_bnd : (sp + 0x060#64).toNat + 64 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hfill := ratchet_coins_fill_bytes_uninit_sym_ok (onExit := onExit)
    dqTape (sp + 0x060#64) nextPtr 64 tape hpl.coins hctx_coins
  sym_call hfill
  have hsimd := step_simd hcs hsimd
  -- Call 2: Scalar::from_bytes_mod_order at +0x0084
  sym_block to 0x84
  have h40_bnd : (sp + 0x040#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have ha0_bnd : (sp + 0x0a0#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hmod := hcurve.scalar_from_bytes_mod_order_ok (onExit := onExit)
    (sp + 0x040#64) (sp + 0x0a0#64) .full (clampScalarBytes sk.bytes.toList) hctx_curve
  sym_call hmod
  have hsimd := step_simd hcs hsimd
  -- Call 3: Load ED25519_BASEPOINT_TABLE ptr and call mul_basepoint_table at +0x0098
  refine reaches_eq_frame (show ctx = ctx from rfl) (by sep_perm) ?_
  refine reaches_intro_ctx_entails (hcurve.edwards.basepoint_table_ptr_ok hctx_ed) ?_
  sym_block to 0x98
  refine reaches_drop_frame (A := ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded
    (pl.symAddr ed25519BasepointTableInnerSym)) (by sep_perm) ?_
  rw [hpl.curve25519.edwards.sym_bp_table_inner]
  have hscalarA_len : (xeddsaScalarA sk).length = 32 := xeddsaScalarA_length sk
  have hscalarA_lt : leBytesToNat (xeddsaScalarA sk) < 2 ^ 255 := leBytesToNat_xeddsaScalarA_lt sk
  have hc0_bnd : (sp + 0x0c0#64).toNat + 160 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hmul := hcurve.edwards.scalar_mul_basepoint_table_ok (onExit := onExit)
    (sp + 0x0c0#64) (sp + 0x0a0#64) .full (xeddsaScalarA sk) hctx_ed
  sym_call hmul
  have hsimd := step_simd hcs hsimd
  sym_open_inv as ⟨edPt, hEdValid⟩
  -- Call 4: EdwardsPoint::compress at +0x00a4
  sym_block to 0xa4
  have h160_bnd : (sp + 0x160#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hcomp := hcurve.edwards.compress_ok (onExit := onExit)
    (sp + 0x160#64) (sp + 0x0c0#64) .full edPt
    (edSmul (leBytesToNat (xeddsaScalarA sk)) edBasepoint) hctx_ed
  sym_call hcomp
  have hsimd := step_simd hcs hsimd
  rw [show encodeEd (edSmul (leBytesToNat (xeddsaScalarA sk)) edBasepoint) = xeddsaCapA sk from rfl]
  -- Demote Ed51Point at [sp+0x0c0..sp+0x160) to uninit
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 0x0c0#64) (ed51Bytes edPt) (length_ed51Bytes edPt))
    (by sep_perm) ?_
  -- Introduce cliSha512IvAtom ROData ptsTo and split stack regions for +0x00a8..+0x00fc
  refine reaches_eq_frame (show ctx = ctx from rfl) (by sep_perm) ?_
  refine reaches_intro_ctx_entails
    (Entails.trans (ctx_ro_sha512IV hctx) (roData_cliSha512IV_ptsTo pl)) ?_
  have hiv_len : (sha512StateBytes sha512IV).length = 64 := sha512StateBytes_length sha512IV
  have hcapA_len : (xeddsaCapA sk).length = 32 := xeddsaCapA_length sk
  sep_rw [Entails.of_eq (show ptsToUninit sp 64 = ptsToUninit (sp + 0#64) 64 by rw [← h0_eq])]
  split_uninit sp 0 32 32
  rw [← h0_eq]
  split_uninit sp 384 1 207
  split_uninit sp 385 8 199
  split_uninit sp 393 8 191
  split_uninit sp 401 8 183
  split_uninit sp 409 7 176
  split_uninit sp 416 32 144
  split_uninit sp 448 64 80
  split_uninit sp 512 32 48
  split_uninit sp 544 32 16
  split_uninit sp 576 8 8
  -- Step +0x00a8 .. +0x00f4 (right before overlapping str x8, [sp, #0x198])
  sym_block to 0xf4
  refine reaches_drop_frame
    (A := ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV))
    (by sep_perm) ?_
  -- Resolve 1-byte overlap at sp + 0x198 before str x8, [sp, #0x198]
  have hff_split :
      ptsTo (sp + 401#64) .full (leBytes64 0xffffffffffffffff#64) =
      (ptsTo (sp + 401#64) .full ((leBytes64 0xffffffffffffffff#64).take 7) ∗
       ptsTo (sp + 408#64) .full ((leBytes64 0xffffffffffffffff#64).drop 7)) := by
    have ha408 : (sp + 401#64) + 7#64 = sp + 408#64 := by dsimp [sp]; bv_omega
    rw [← ha408]
    exact ptsTo_split_k (sp + 401#64) .full (leBytes64 0xffffffffffffffff#64) 7
      (by decide) (by dsimp [sp]; bv_omega)
  sep_rw [Entails.of_eq hff_split]
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 408#64)
    ((leBytes64 0xffffffffffffffff#64).drop 7) (n := 1) rfl) (by sep_perm) ?_
  merge_uninit sp 408 1 7
  -- Step +0x00f4 .. +0x00fc (str x8, [sp, #0x198]; stp q0, q1, [sp, #0x1a0])
  sym_block to 0xfc
  -- Simplify loaded slices and merge savedIV, st0, prefix ++ clampSk
  rw [readSlice_byte31_eq hcapA_len,
      readSlice_32_lo 0 (by omega), readSlice_32_hi 0 (by omega),
      readSlice_32_lo 32 (by omega), readSlice_32_hi 32 (by omega),
      pair_leBytes128_32 hcl_len]
  have hm_savedIV :
      (ptsTo sp .full (((sha512StateBytes sha512IV).drop 48).take 16 ++
         ((sha512StateBytes sha512IV).drop 32).take 16) ∗
       ptsTo (sp + 32#64) .full (((sha512StateBytes sha512IV).drop 16).take 16 ++
         ((sha512StateBytes sha512IV).drop 0).take 16)) =
      ptsTo sp .full xeddsaSavedIvBytes := by
    rw [ptsTo_merge_at sp .full _ _ 32 (by simp [hiv_len]) (by simp [hiv_len])]
    unfold xeddsaSavedIvBytes
    simp [List.append_assoc]
  refine reaches_eq_frame hm_savedIV (by sep_perm) ?_
  have hm_iv0 :
      (ptsTo (sp + 512#64) .full (((sha512StateBytes sha512IV).drop 0).take 16 ++
         ((sha512StateBytes sha512IV).drop 16).take 16) ∗
       ptsTo (sp + 544#64) .full (((sha512StateBytes sha512IV).drop 32).take 16 ++
         ((sha512StateBytes sha512IV).drop 48).take 16)) =
      ptsTo (sp + 0x200#64) .full (sha512StateBytes sha512IV) := by
    have ha544 : sp + 544#64 = (sp + 512#64) + 32#64 := by dsimp [sp]; bv_omega
    rw [ha544, ptsTo_merge_at (sp + 512#64) .full _ _ 32 (by simp [hiv_len]) (by simp [hiv_len])]
    have h1 : ((sha512StateBytes sha512IV).drop 0).take 16 ++
        ((sha512StateBytes sha512IV).drop 16).take 16 = (sha512StateBytes sha512IV).take 32 := by
      have htd := List.take_append_drop 16 ((sha512StateBytes sha512IV).take 32)
      rw [List.take_take, List.drop_take] at htd; simpa using htd
    have h2 : ((sha512StateBytes sha512IV).drop 32).take 16 ++
        ((sha512StateBytes sha512IV).drop 48).take 16 = (sha512StateBytes sha512IV).drop 32 := by
      have htd := List.take_append_drop 16 ((sha512StateBytes sha512IV).drop 32)
      rw [List.drop_drop, show (32 + 16 : Nat) = 48 from rfl,
          ← List.take_of_length_le (by simp [hiv_len] : ((sha512StateBytes sha512IV).drop 48).length ≤ 16)] at htd
      exact htd
    rw [h1, h2, List.take_append_drop]
  refine reaches_eq_frame hm_iv0 (by sep_perm) ?_
  have hm_pref_cl :
      (ptsTo (sp + 384#64) .full [0xfe#8] ∗
       ptsTo (sp + 385#64) .full (leBytes64 0xffffffffffffffff#64) ∗
       ptsTo (sp + 393#64) .full (leBytes64 0xffffffffffffffff#64) ∗
       ptsTo (sp + 401#64) .full ((leBytes64 0xffffffffffffffff#64).take 7) ∗
       ptsTo (sp + 408#64) .full (leBytes64 0xffffffffffffffff#64) ∗
       ptsTo (sp + 416#64) .full (clampScalarBytes sk.bytes.toList)) =
      ptsTo (sp + 0x180#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) := by
    have ha385 : sp + 385#64 = (sp + 384#64) + 1#64 := by dsimp [sp]; bv_omega
    have ha393 : sp + 393#64 = (sp + 384#64) + 9#64 := by dsimp [sp]; bv_omega
    have ha401 : sp + 401#64 = (sp + 384#64) + 17#64 := by dsimp [sp]; bv_omega
    have ha408 : sp + 408#64 = (sp + 384#64) + 24#64 := by dsimp [sp]; bv_omega
    have ha416 : sp + 416#64 = (sp + 384#64) + 32#64 := by dsimp [sp]; bv_omega
    rw [ha385, ha393, ha401, ha408, ha416,
        ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        ptsTo_merge_at (sp + 384#64) .full _ _ 1 rfl (by decide),
        ptsTo_merge_at (sp + 384#64) .full _ _ 9 (by decide) (by decide),
        ptsTo_merge_at (sp + 384#64) .full _ _ 17 (by decide) (by decide),
        ptsTo_merge_at (sp + 384#64) .full _ _ 24 (by decide) (by decide),
        xeddsaPrefixBytes_decomp,
        ptsTo_merge_at (sp + 384#64) .full _ _ 32 xeddsaPrefixBytes_length (by rw [hcl_len]; decide)]
  refine reaches_eq_frame hm_pref_cl (by sep_perm) ?_
  -- Refold PrivateKeyAt privKeyPtr dqSk sk
  have hpriv_fold : ptsTo privKeyPtr dqSk sk.bytes.toList ⊢ PrivateKeyAt privKeyPtr dqSk sk := by
    unfold PrivateKeyAt; exact Carbon.pure_sepConj_intro_left hprivBnd Entails.rfl
  sep_rw [hpriv_fold]
  -- Branch on cmp x20, #0x3f; b.hi +0x120
  sym_branch hbr_msg
  · -- Branch A: 64 ≤ msg.length (b.hi taken -> +0x120)
    have hmsg_ge64 : 64 ≤ msg.length := by
      by_contra hlt
      have hle63 : msg.length ≤ 63 := by omega
      have : decide ((63#64 : BitVec 64) < BitVec.ofNat 64 msg.length) = false := by
        rw [decide_eq_false_iff_not, BitVec.lt_def]
        simp [BitVec.toNat_ofNat]; omega
      rw [this] at hbr_msg; exact Bool.false_ne_true hbr_msg
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_msg_ge64_120_ok hpl hctx hhw_bit hhwcap hstack hsp h1328
      hmsgLt hmsg_ge64 hmsgBnd (rb := rbCur) rfl rfl rfl rfl rfl rfl rfl rfl (keep_simd hsimd) hcont)
    dsimp only [rbCur, sp]
    exact Entails.of_eq (by sep_perm)
  · -- Branch B: msg.length ≤ 63 (fallthrough +0x100..+0x11c -> +0x1d0)
    have hmsg_lt64 : msg.length < 64 := by
      by_contra hge
      have hge64 : 64 ≤ msg.length := by omega
      have : decide ((63#64 : BitVec 64) < BitVec.ofNat 64 msg.length) = true := by
        rw [decide_eq_true_iff, BitVec.lt_def]
        simp [BitVec.toNat_ofNat]; omega
      rw [this] at hbr_msg; exact Bool.noConfusion hbr_msg
    have hsplit_64 :
        ptsToUninit (sp + 0x1c0#64) 64 =
        (ptsToUninit (sp + 0x1c0#64) msg.length ∗
         ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 (64 + msg.length)) (127 - (64 + msg.length)) ∗
         ptsToUninit (sp + 0x1ff#64) 1) := by
      have ha_mid : (sp + 0x1c0#64) + BitVec.ofNat 64 msg.length =
          (sp + 0x180#64) + BitVec.ofNat 64 (64 + msg.length) := by dsimp [sp]; bv_omega
      have ha_1ff : (sp + 0x1c0#64) + 63#64 = sp + 0x1ff#64 := by dsimp [sp]; bv_omega
      have h1 : ptsToUninit (sp + 0x1c0#64) 64 =
          (ptsToUninit (sp + 0x1c0#64) 63 ∗ ptsToUninit (sp + 0x1ff#64) 1) := by
        rw [← ha_1ff]
        exact ptsToUninit_add (addr := sp + 0x1c0#64) (m := 63) (n := 1) (by dsimp [sp]; bv_omega)
      have h2 : ptsToUninit (sp + 0x1c0#64) 63 =
          (ptsToUninit (sp + 0x1c0#64) msg.length ∗
           ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 (64 + msg.length)) (127 - (64 + msg.length))) := by
        rw [← ha_mid]
        have hsum : msg.length + (127 - (64 + msg.length)) = 63 := by omega
        rw [← hsum]
        exact ptsToUninit_add (addr := sp + 0x1c0#64) (m := msg.length)
          (n := 127 - (64 + msg.length)) (by dsimp [sp]; bv_omega)
      rw [h1, h2, sepConj_assoc]
    sep_rw [Entails.of_eq hsplit_64]
    sym_block to 0x10c
    have htoNat_msg : (BitVec.ofNat 64 msg.length).toNat = msg.length := by
      simp [BitVec.toNat_ofNat]; omega
    sep_rw [Entails.of_eq (show ptsToUninit (sp + 0x1c0#64) msg.length =
      ptsToUninit (sp + 0x1c0#64) (BitVec.ofNat 64 msg.length).toNat by rw [htoNat_msg])]
    have h1c0_bnd : (sp + 0x1c0#64).toNat + (BitVec.ofNat 64 msg.length).toNat ≤ 2 ^ 64 := by
      rw [htoNat_msg]; dsimp [sp]; bv_omega
    sym_call (memcpy_from_ctx hpl hctx dqMsg msg)
    have hsimd := step_simd hcs hsimd
    sym_open_inv as ⟨_⟩
    sym_block to 0x11c
    sym_step
    rw [orr64_w32_of_lt64 hmsg_lt64, orr64_w8_of_lt64 hmsg_lt64, and_ff_of_lt128 (by omega)]
    -- Merge (prefix ++ clampSk) ++ msg at sp + 0x180
    have hm_preZ :
        (ptsTo (sp + 0x180#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗
         ptsTo (sp + 0x1c0#64) .full msg) =
        ptsTo (sp + 0x180#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg) := by
      have ha1c0 : sp + 0x1c0#64 = (sp + 0x180#64) + 64#64 := by dsimp [sp]; bv_omega
      rw [ha1c0, ptsTo_merge_at (sp + 0x180#64) .full _ msg 64
        (by simp [xeddsaPrefixBytes_length, hcl_len]) (by omega)]
    refine reaches_eq_frame hm_preZ (by sep_perm) ?_
    set preZ := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
    have hpreZ_len : preZ.length = 64 + msg.length := by
      simp [preZ, xeddsaPrefixBytes_length, hcl_len]; omega
    have hn0_0 : preZ.length / 128 = 0 := by omega
    have hpos_eq : preZ.length % 128 = 64 + msg.length := by omega
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_appendZ_overflow_1d0_ok hpl hctx hhw_bit hhwcap hstack hsp h1328
      hmsgLt (by rw [hpos_eq]; omega) (rb := rbCur) rfl rfl (by dsimp [rbCur]; rw [hpos_eq])
      rfl rfl rfl rfl rfl rfl (keep_simd hsimd) hcont)
    dsimp only [rbCur, sp, preZ] at *
    rw [hn0_0, hpos_eq, chunks128_zero, List.foldl_nil, Nat.mul_zero, List.drop_zero]
    exact Entails.of_eq (by sep_perm)

end LibsignalBinary.Proofs.Cli.KeygenXeddsaSignHash1
