/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2

/-!
# `try_decrypt_with_state<Coins>` Stage 1a Helpers (`Cli.HandshakeTryDecrypt3a`)

Proves shared layout/log-off combinators plus Stage 1a (`+0x000..+0x1e8`: prologue and
`is_self_send` computation) of `try_decrypt_with_state<Coins>` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  emp_sepConj sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right sepImp_intro sepImp_mp ptsTo_append ptsToUninit_add
  ptsTo_va_bound extract_pers extract_pers_eq
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey TripleRatchet MessageType)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte RustVecU8Own PublicKeyAt IdentityKeyAt OptSenderChainAt
  ProtoChainData ProtoChainSliceOwn VecProtoChainOwn RatchetStateOwn TripleRatchetOwn
  ProtoSessionData SessionStructureOwn ProtocolAddressOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey LocalIkResultOwn RemoteIkResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
  ptsToU64_pair_eq SimdCsEq simdCsEq_upd simdCsEq_v8_15 simdCsEq_step
  reloc_ptsTo reloc_pair reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  evalIsSelfSend tryDecryptStackNeed reloc_publicKey reloc_optSenderChain
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecSavedGprs)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2 (reaches_apply_sub)

/-! ## 1. Shared Pure & Layout Helpers -/

theorem simdCsEq_call {r0 r1 r1' r2 : MachineRegs} (h1 : SimdCsEq r0 r1)
    (h2 : CalleeSavedPreserved r1' r2)
    (h8 : r1'.simd.v8 = r1.simd.v8 := by rfl) (h9 : r1'.simd.v9 = r1.simd.v9 := by rfl)
    (h10 : r1'.simd.v10 = r1.simd.v10 := by rfl) (h11 : r1'.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r1'.simd.v12 = r1.simd.v12 := by rfl) (h13 : r1'.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r1'.simd.v14 = r1.simd.v14 := by rfl) (h15 : r1'.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCsEq r0 r2 :=
  simdCsEq_step (simdCsEq_v8_15 h1 h8 h9 h10 h11 h12 h13 h14 h15) h2 rfl

theorem leBytes32_word32_eq {bs : List (BitVec 8)} {off : Nat} (h : off + 4 ≤ bs.length := by simp) :
    leBytes32 (word32OfBytesLE bs off) = (bs.drop off).take 4 :=
  Carbon.Pure.leBytes32_word32OfBytesLE h

theorem leBytes64_word64_eq {bs : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ bs.length := by simp) :
    leBytes64 (word64OfBytesLE bs off) = (bs.drop off).take 8 :=
  Carbon.Pure.leBytes64_word64OfBytesLE h

theorem leBytes16_word16_eq (b0 b1 : BitVec 8) :
    leBytes16 ((BitVec.zeroExtend 64 (word16OfBytesLE [b0, b1] 0)).truncate 16) = [b0, b1] := by
  rw [show (BitVec.zeroExtend 64 (word16OfBytesLE [b0, b1] 0)).truncate 16 = word16OfBytesLE [b0, b1] 0 by bv_omega]
  exact Carbon.Pure.leBytes16_word16OfBytesLE (by simp)

theorem reaches_with_maxLogOff {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hlog : ctx ⊢ ptsTo (pl.symAddr maxLogLevelFilterSym) .discarded (leBytes64 0#64))
    (hp : P ⊢ ctx ∗ R)
    (hk : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 →
      Reaches onExit pc (ptsTo (pl.symAddr maxLogLevelFilterSym) .discarded (leBytes64 0#64) ∗ ctx ∗ R) post) :
    Reaches onExit pc P post := by
  have hbnd : ctx ⊢ ⌜(pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.symAddr maxLogLevelFilterSym) .discarded (leBytes64 0#64) := by
    refine Entails.trans hlog (Entails.trans (extract_pers (ptsTo_va_bound (by decide))) ?_)
    exact pure_sepConj_elim_left fun hva =>
      pure_sepConj_intro_left (Nat.le_trans hva (by decide : Arm64.USER_VA_LIMIT ≤ 2 ^ 64)) Entails.rfl
  refine Reaches.mono_pre (Entails.trans hp (sepConj_mono_left R (extract_pers hbnd))) ?_
  rw [sepConj_assoc, sepConj_assoc]
  exact Reaches.pure_left hk

theorem reaches_clear_discarded {onExit : ProcessOutcome → Prop} {pc a : BitVec 64}
    {bs : List (BitVec 8)} {ctx R1 R2 : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hd : ctx ⊢ ptsTo a .discarded bs) (hk : Reaches onExit pc (ctx ∗ R1 ∗ R2) post) :
    Reaches onExit pc (ctx ∗ R1 ∗ ptsTo a .discarded bs ∗ R2) post := by
  have heq : (ctx ∗ R1 ∗ ptsTo a .discarded bs ∗ R2) = (ctx ∗ R1 ∗ R2) := by
    calc (ctx ∗ R1 ∗ ptsTo a .discarded bs ∗ R2)
      _ = ((ptsTo a .discarded bs ∗ ctx) ∗ R1 ∗ R2) := by sep_perm
      _ = (ctx ∗ R1 ∗ R2) := by rw [← extract_pers_eq hd]
  rwa [heq]

theorem reaches_absorb_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {bs : List (BitVec 8)} {P R : SepProp} (base p : BitVec 64) (m n : Nat) {post : BitVec 64 → SepProp}
    (hmn : m + n < 2 ^ 64) (hp : base + BitVec.ofNat 64 m = p) (hlen : bs.length = n)
    (hperm : P ⊢ (ptsToUninit base m ∗ ptsTo p .full bs) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit base (m + n) ∗ R) post) :
    Reaches onExit pc P post := by
  have hp' : (ptsToUninit base m ∗ ptsTo p .full bs) ∗ R ⊢ ptsTo p .full bs ∗ (ptsToUninit base m ∗ R) :=
    Entails.of_eq (by sep_perm)
  exact reaches_forget_ptsTo p n (Entails.trans hperm hp') hlen
    (reaches_merge_uninit base m n (Nat.le_of_lt hmn) (by rw [hp]; sep_frame) hk)

theorem list_len32_elems {α : Type} {l : List α} (h : l.length = 32) :
    ∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
       b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : α),
      l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
           b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at h; try omega
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private theorem word64_trunc8_eq {bs : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ bs.length := by simp) :
    (word64OfBytesLE bs off).truncate 8 = (bs.drop off).headD 0#8 := by
  have ht : (word64OfBytesLE bs off).truncate 8 = (word64OfBytesLE bs off).extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
  rw [ht]; have hh := congrArg (fun l => l.headD 0#8) (Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := off) h)
  cases hd : bs.drop off with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons x xs => simpa [leBytes64, hd] using hh

private theorem extr8_word64 (b22 : BitVec 8) (w : BitVec 64) :
    leBytes64 (((BitVec.zeroExtend 64 b22 ++ w) >>> 8).truncate 64) = (leBytes64 w).drop 1 ++ [b22] := by
  have hlo (k : Nat) (hk : k < 7) : (((BitVec.zeroExtend 64 b22 ++ w) >>> 8).truncate 64).extractLsb' (8 * k) 8 = w.extractLsb' (8 * (k + 1)) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases k <;> interval_cases i <;>
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;> rfl
  have hhi : (((BitVec.zeroExtend 64 b22 ++ w) >>> 8).truncate 64).extractLsb' 56 8 = b22 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;>
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;> rfl
  unfold leBytes64; simp [hlo 0 (by omega), hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hhi]

theorem tripleRatchetOwn_word0_and_tail256 {block : BitVec 64 → Nat → SepProp}
    {src dst : BitVec 64} {tr : TripleRatchet (List (BitVec 8))} (hdst : dst.toNat + 264 ≤ 2 ^ 64) :
    TripleRatchetOwn block src .full tr ⊢
      ∃ₛ (w0 : BitVec 64) (tail256 : List (BitVec 8)),
        ⌜tail256.length = 256 ∧ w0 ≠ 0xffffffffffffffff#64⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail256 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail256) -∗
          TripleRatchetOwn block dst .full tr) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn]; refine pure_sepConj_elim_left fun _ => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun padRs => ?_
  have hp_rs : ∀ (P1 R1 : SepProp) (φ : Prop), ((⌜φ⌝ ∗ P1) ∗ R1) = (⌜φ⌝ ∗ (P1 ∗ R1)) := by intros; sep_perm
  rw [hp_rs]; refine pure_sepConj_elim_left fun ⟨_, hpadRs⟩ => ?_
  let chs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  have hassoc_top : ∀ (V R1 R2 : SepProp), ((V ∗ R1) ∗ R2) = (V ∗ (R1 ∗ R2)) := by intros; sep_perm
  rw [hassoc_top]; conv_lhs => enter [1]; dsimp only [VecProtoChainOwn]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  rw [hp_rs]; refine pure_sepConj_elim_left fun ⟨_, hchle, hcap63, h104lt, hbnz, hbal, hbbnd⟩ => ?_
  have hw_ne : BitVec.ofNat 64 cap ≠ 0xffffffffffffffff#64 := by bv_omega
  let hdr16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 chs.length)
  have h16_src : (ptsToU64 (src + 8#64) .full bufPtr ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 chs.length)) =
      ptsTo (src + 8#64) .full hdr16 := by
    rw [show src + 16#64 = (src + 8#64) + 8#64 by bv_omega]; exact ptsToU64_pair_eq _ _ _
  have h16_dst : ptsTo (dst + 8#64) .full hdr16 =
      (ptsToU64 (dst + 8#64) .full bufPtr ∗ ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 chs.length)) := by
    rw [show dst + 16#64 = (dst + 8#64) + 8#64 by bv_omega]; exact (ptsToU64_pair_eq _ _ _).symm
  let Hbuf : SepProp := if cap = 0 then emp else ProtoChainSliceOwn block bufPtr .full chs ∗
    (if Dfrac.full = Dfrac.full then
       ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗ block bufPtr (104 * cap)
     else emp)
  have hr16 := reloc_ptsTo .full hdr16; rw [show hdr16.length = 16 from rfl] at hr16
  have hrk := reloc_ptsTo .full (keyToBytes32 tr.ratchet.rootKey)
  have hrm := reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))
  have hrp := reloc_ptsTo .full (leBytes32 tr.ratchet.previousCounter)
  have hrt := reloc_ptsTo .full padRs; rw [hpadRs] at hrt
  rw [show (keyToBytes32 tr.ratchet.rootKey).length = 32 by simp [keyToBytes32]] at hrk
  rw [show (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)).length = 8 by simp [leBytes64]] at hrm
  rw [show (leBytes32 tr.ratchet.previousCounter).length = 4 by simp [leBytes32]] at hrp
  have hr256 := reloc_pair hr16 (reloc_pair (reloc_optSenderChain .full tr.ratchet.senderChain)
    (reloc_pair hrk (reloc_pair hrm (reloc_pair hrp (reloc_pair hrt
      (reloc_pair (reloc_vecU8 block .full tr.pqrState)
        (reloc_pair (reloc_publicKey .full tr.localIdentityKey.publicKey)
          (reloc_publicKey .full tr.remoteIdentityKey.publicKey)))))))) (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hr256
  have heq_p : ∀ p : BitVec 64, p.toNat + 264 ≤ 2 ^ 64 →
      (ptsTo (p + 8#64) .full hdr16 ∗ OptSenderChainAt ((p + 8#64) + 16#64) .full tr.ratchet.senderChain ∗
        ptsTo (((p + 8#64) + 16#64) + 104#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsTo ((((p + 8#64) + 16#64) + 104#64) + 32#64) .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
        ptsTo (((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) .full (leBytes32 tr.ratchet.previousCounter) ∗
        ptsTo ((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) .full padRs ∗
        RustVecU8Own block (((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) .full tr.pqrState ∗
        PublicKeyAt ((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) .full tr.localIdentityKey.publicKey ∗
        PublicKeyAt (((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) + 32#64) .full tr.remoteIdentityKey.publicKey) =
      (ptsTo (p + 8#64) .full hdr16 ∗ OptSenderChainAt (p + 0x18#64) .full tr.ratchet.senderChain ∗
        ptsTo (p + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (p + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (p + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (p + 0xac#64) .full padRs ∗
        RustVecU8Own block (p + 0xb0#64) .full tr.pqrState ∗
        IdentityKeyAt (p + 0xc8#64) .full tr.localIdentityKey ∗ IdentityKeyAt (p + 0xe8#64) .full tr.remoteIdentityKey) := by
    intro p _; dsimp only [ptsToU64, ptsToU32, IdentityKeyAt]
    rw [show (p + 8#64) + 16#64 = p + 0x18#64 by bv_omega, show (p + 0x18#64) + 104#64 = p + 0x80#64 by bv_omega,
        show (p + 0x80#64) + 32#64 = p + 0xa0#64 by bv_omega, show (p + 0xa0#64) + 8#64 = p + 0xa8#64 by bv_omega,
        show (p + 0xa8#64) + 4#64 = p + 0xac#64 by bv_omega, show (p + 0xac#64) + 4#64 = p + 0xb0#64 by bv_omega,
        show (p + 0xb0#64) + 24#64 = p + 0xc8#64 by bv_omega, show (p + 0xc8#64) + 32#64 = p + 0xe8#64 by bv_omega]
  have hlhs_perm :
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 chs.length) ∗ Hbuf) ∗
        (OptSenderChainAt (src + 0x18#64) .full tr.ratchet.senderChain ∗ ptsTo (src + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
          ptsToU64 (src + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (src + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (src + 0xac#64) .full padRs) ∗
        RustVecU8Own block (src + 0xb0#64) .full tr.pqrState ∗
        IdentityKeyAt (src + 0xc8#64) .full tr.localIdentityKey ∗ IdentityKeyAt (src + 0xe8#64) .full tr.remoteIdentityKey) =
      (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ Hbuf ∗
        (ptsTo (src + 8#64) .full hdr16 ∗ OptSenderChainAt (src + 0x18#64) .full tr.ratchet.senderChain ∗
          ptsTo (src + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
          ptsToU64 (src + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (src + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (src + 0xac#64) .full padRs ∗
          RustVecU8Own block (src + 0xb0#64) .full tr.pqrState ∗
          IdentityKeyAt (src + 0xc8#64) .full tr.localIdentityKey ∗ IdentityKeyAt (src + 0xe8#64) .full tr.remoteIdentityKey)) := by
    have hp1 : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 chs.length) ∗ Hbuf) =
        (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗
          (ptsToU64 (src + 8#64) .full bufPtr ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 chs.length)) ∗ Hbuf) := by sep_perm
    rw [hp1, h16_src]; sep_perm
  change ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗
    ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 chs.length) ∗ Hbuf) ∗
    (OptSenderChainAt (src + 0x18#64) .full tr.ratchet.senderChain ∗ ptsTo (src + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
      ptsToU64 (src + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (src + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (src + 0xac#64) .full padRs) ∗
    RustVecU8Own block (src + 0xb0#64) .full tr.pqrState ∗
    IdentityKeyAt (src + 0xc8#64) .full tr.localIdentityKey ∗ IdentityKeyAt (src + 0xe8#64) .full tr.remoteIdentityKey) ⊢ _
  rw [hlhs_perm, ← heq_p src (by omega)]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hr256)) ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_right]; refine sepExists_elim fun tail256 => ?_
  have hp_pure : ∀ (A B R : SepProp) (φ : Prop), (A ∗ B ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ R)) := by intros; sep_perm
  rw [hp_pure]; refine pure_sepConj_elim_left fun ht256 => ?_
  refine Entails.trans ?_ (sepExists_intro (fun w0 => ∃ₛ t256 : List (BitVec 8),
    ⌜t256.length = 256 ∧ w0 ≠ 0xffffffffffffffff#64⌝ ∗ ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full t256 ∗
    ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full t256) -∗ TripleRatchetOwn block dst .full tr)) (BitVec.ofNat 64 cap))
  refine Entails.trans ?_ (sepExists_intro (fun t256 =>
    ⌜t256.length = 256 ∧ BitVec.ofNat 64 cap ≠ 0xffffffffffffffff#64⌝ ∗
    ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsTo (src + 8#64) .full t256 ∗
    ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full t256) -∗ TripleRatchetOwn block dst .full tr)) tail256)
  rw [pure_eq_emp ⟨ht256, hw_ne⟩, emp_sepConj]
  have hp_mid : ∀ (W0 Bk T256 Wand : SepProp), (W0 ∗ Bk ∗ (T256 ∗ Wand)) = (W0 ∗ T256 ∗ (Bk ∗ Wand)) := by intros; sep_perm
  rw [hp_mid]; refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  have hp_apply : ∀ (Bk Wand W0 T256 : SepProp), ((Bk ∗ Wand) ∗ (W0 ∗ T256)) = (W0 ∗ Bk ∗ (Wand ∗ T256)) := by intros; sep_perm
  rw [hp_apply]; refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_mp _ _))) ?_
  rw [heq_p dst hdst, h16_dst]; dsimp only [TripleRatchetOwn, RatchetStateOwn]
  rw [pure_eq_emp hdst, emp_sepConj]
  have hp_out :
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ Hbuf ∗
        ((ptsToU64 (dst + 8#64) .full bufPtr ∗ ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 chs.length)) ∗
          OptSenderChainAt (dst + 0x18#64) .full tr.ratchet.senderChain ∗ ptsTo (dst + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
          ptsToU64 (dst + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (dst + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (dst + 0xac#64) .full padRs ∗
          RustVecU8Own block (dst + 0xb0#64) .full tr.pqrState ∗
          IdentityKeyAt (dst + 0xc8#64) .full tr.localIdentityKey ∗ IdentityKeyAt (dst + 0xe8#64) .full tr.remoteIdentityKey)) =
      (((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 chs.length) ∗ Hbuf) ∗
        (OptSenderChainAt (dst + 0x18#64) .full tr.ratchet.senderChain ∗ ptsTo (dst + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
          ptsToU64 (dst + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (dst + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (dst + 0xac#64) .full padRs)) ∗
        RustVecU8Own block (dst + 0xb0#64) .full tr.pqrState ∗
        IdentityKeyAt (dst + 0xc8#64) .full tr.localIdentityKey ∗ IdentityKeyAt (dst + 0xe8#64) .full tr.remoteIdentityKey) := by sep_perm
  rw [hp_out]; refine sepConj_mono_left _ ?_
  refine Entails.trans ?_ (sepExists_intro (fun pd =>
    ⌜dst.toNat + 176 ≤ 2 ^ 64 ∧ pd.length = 4⌝ ∗ VecProtoChainOwn block dst .full chs ∗
      OptSenderChainAt (dst + 0x18#64) .full tr.ratchet.senderChain ∗
      ptsTo (dst + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
      ptsToU64 (dst + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (dst + 0xa8#64) .full tr.ratchet.previousCounter ∗ ptsTo (dst + 0xac#64) .full pd) padRs)
  rw [pure_eq_emp ⟨by omega, hpadRs⟩, emp_sepConj]; refine sepConj_mono_left _ ?_
  dsimp only [VecProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨by omega, hchle, hcap63, h104lt, hbnz, hbal, hbbnd⟩, emp_sepConj]; exact Entails.rfl

/-! ## 2. Stage 1a (`+0x000..+0x1e8`): Prologue & `is_self_send` Computation -/

private theorem try_decrypt_prologue_local_ik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (hpl : CliHrmPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 : MachineRegs) (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64)
    (sd : ProtoSessionData) (msgType : MessageType) (sessType : BitVec 64)
    (hsp_al0 : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = statePtr) (hx2 : rb0.x2 = senderPtr)
    (hx3 : rb0.x3 = receiverPtr) (hx4 : rb0.x4 = smPtr)
    (hx5 : rb0.x5.truncate 8 = messageTypeByte msgType) (hx6 : rb0.x6 = sessType)
    (hloc_len : sd.localIdentityPublic.length < 2 ^ 63) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id)
      (pl.atomAddr tryDecryptWithStateAtom.id + 0x054#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
        SessionStructureOwn m.Block statePtr .full sd)
      (∃ₛ rbA : MachineRegs,
        ⌜1504 ≤ rb0.sp.toNat ∧ spF.toNat % 16 = 0 ∧ spF.toNat + 1504 ≤ 2 ^ 64 ∧
          rbA.sp = spF ∧ rbA.x29 = spF + 0x580#64 ∧
          rbA.x19 = sretPtr ∧ rbA.x20 = spF + 0x140#64 ∧ rbA.x21 = statePtr ∧
          rbA.x22 = smPtr ∧ rbA.x23 = spF + 0x500#64 ∧
          rbA.x24.truncate 8 = messageTypeByte msgType ∧
          rbA.x26.truncate 8 = sessType.truncate 8 ∧ rbA.x28 = receiverPtr ∧
          SimdCsEq rb0 rbA⌝ ∗
        regsOwn rbA ∗ StackBelow spF innerNeed ∗
        ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x28 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
        LocalIkResultOwn m.Block (spF + 0x190#64) .full (decodeIdentityKey sd.localIdentityPublic) ∗
        ptsToUninit (spF + 0x1c8#64) 0x3b8 ∗
        TryDecSavedGprs spF rb0 ∗ SessionStructureOwn m.Block statePtr .full sd) := by
  intro spF innerNeed; unfold ReachesAt
  have hven50 := hpl.no_veneers tryDecryptWithStateAtom.id 0x50
  have hneed_eq : tryDecryptStackNeed m pops = innerNeed + 1504 := by dsimp only [tryDecryptStackNeed, innerNeed]; omega
  rw [hneed_eq]; sym_stack_alloc 1504
  have hsp_bound : 1504 ≤ rb0.sp.toNat := ‹_›
  rw [show innerNeed + 1504 - 1504 = innerNeed by omega]
  have hsp_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_top : spF.toNat + 1504 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hr0 : rb0 = { rb0 with x0 := sretPtr, x1 := statePtr, x2 := senderPtr, x3 := receiverPtr, x4 := smPtr, x6 := sessType } := by
    rcases rb0 with ⟨⟩; dsimp only at hx0 hx1 hx2 hx3 hx4 hx6 ⊢; rw [hx0, hx1, hx2, hx3, hx4, hx6]
  conv => enter [3, 2, 2, 2, 1, 1]; rw [hr0]
  sym_steps to 0x050
  have hn_sp : rb0.sp - 1504#64 = spF := rfl
  have hn_sp2 : rb0.sp - 96#64 - 1408#64 = spF := by dsimp only [spF]; bv_omega
  have hn_29 : rb0.sp - 96#64 = spF + 0x580#64 := by dsimp only [spF]; bv_omega
  have hn_23 : (spF + 0x580#64) - 128#64 = spF + 0x500#64 := by bv_omega
  rw [hn_sp2, hn_29, hn_23, hn_sp, show (spF + 8#64) + 48#64 = spF + 0x38#64 by bv_omega,
      show spF + 1408#64 = spF + 0x580#64 from rfl, show spF + 1424#64 = spF + 0x590#64 from rfl,
      show (spF + 0x590#64) + 16#64 = spF + 0x5a0#64 by bv_omega, show (spF + 0x5a0#64) + 16#64 = spF + 0x5b0#64 by bv_omega,
      show (spF + 0x5b0#64) + 16#64 = spF + 0x5c0#64 by bv_omega, show (spF + 0x5c0#64) + 16#64 = spF + 0x5d0#64 by bv_omega]
  have hfold_gprs : (ptsTo (spF + 0x580#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spF + 0x590#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo (spF + 0x5a0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo (spF + 0x5b0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (spF + 0x5c0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (spF + 0x5d0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢ TryDecSavedGprs spF rb0 := Entails.rfl
  refine reaches_apply_sub hfold_gprs (by sep_frame; exact Entails.rfl) ?_
  have hsplit_sret56 : ptsToUninit (spF + 0x38#64) 1352 =
      (ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 56 ∗ ptsToUninit (spF + 0x1c8#64) 0x3b8) := by
    have s1 := ptsToUninit_add (addr := spF + 0x38#64) (m := 0x158) (n := 1008) (by decide)
    have s2 := ptsToUninit_add (addr := spF + 0x190#64) (m := 56) (n := 0x3b8) (by decide)
    rw [show (spF + 0x38#64) + BitVec.ofNat 64 0x158 = spF + 0x190#64 by bv_omega] at s1
    rw [show (spF + 0x190#64) + BitVec.ofNat 64 56 = spF + 0x1c8#64 by bv_omega] at s2
    rw [show (1352 : Nat) = 0x158 + 1008 from rfl, s1, show (1008 : Nat) = 56 + 0x3b8 from rfl, s2]
  sep_rw [Entails.of_eq hsplit_sret56]
  have hsret_al8 : (spF + 0x190#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  sym_call (pext.session_state_local_ik_ok (spF + 0x190#64) statePtr .full sd)
  have hsA : SimdCsEq rb0 _ := simdCsEq_call (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ‹CalleeSavedPreserved _ _›
  sym_bind_regs rbA
  have h24A : rbA.x24.truncate 8 = messageTypeByte msgType := by simpa [rbA] using hx5
  dsimp only [ptsToU64]; sym_pack_post [rbA]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
private theorem try_decrypt_self_send_remote_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortPre : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (hpl : CliHrmPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 rbB : MachineRegs) (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64) (dqS dqR : Dfrac)
    (sd : ProtoSessionData) (localIk remoteIk : IdentityKey) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik : decodeIdentityKey sd.localIdentityPublic = .ok localIk) (hemp : ¬ sd.remoteIdentityPublic.isEmpty = true)
    (hrik : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0) (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64)
    (hb_sp : rbB.sp = rb0.sp - 0x5e0#64) (hb_29 : rbB.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hb_19 : rbB.x19 = sretPtr) (hb_20 : rbB.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hb_21 : rbB.x21 = statePtr)
    (hb_22 : rbB.x22 = smPtr) (hb_23 : rbB.x23 = (rb0.sp - 0x5e0#64) + 0x500#64)
    (ha_24 : rbB.x24.truncate 8 = messageTypeByte msgType) (ha_26 : rbB.x26.truncate 8 = sessType.truncate 8)
    (hb_28 : rbB.x28 = receiverPtr) (hsB : SimdCsEq rb0 rbB) :
    let spF := rb0.sp - 0x5e0#64; let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x0a0#64) (pl.atomAddr tryDecryptWithStateAtom.id + 0x1e8#64)
      (ctx ∗ regsOwn rbB ∗ StackBelow spF innerNeed ∗ ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x28 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
        RemoteIkResultOwn m.Block (spF + 0x190#64) .full (.ok (some remoteIk)) ∗ ptsToUninit (spF + 0x1c8#64) 0x338 ∗
        ptsTo (spF + 0x500#64) .full localIk.publicKey.bytes.toList ∗ ptsToUninit (spF + 0x520#64) 0x60 ∗
        TryDecSavedGprs spF rb0 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗ ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
      (∃ₛ rb1 : MachineRegs,
        ⌜1504 ≤ rb0.sp.toNat ∧ spF.toNat % 16 = 0 ∧ spF.toNat + 1504 ≤ 2 ^ 64 ∧ rb1.sp = spF ∧ rb1.x29 = spF + 0x580#64 ∧
          rb1.x19 = sretPtr ∧ rb1.x20 = spF + 0x140#64 ∧ rb1.x21 = statePtr ∧ rb1.x22 = smPtr ∧ rb1.x23 = spF + 0x500#64 ∧
          rb1.x24.truncate 8 = messageTypeByte msgType ∧ rb1.x26.truncate 8 = sessType.truncate 8 ∧ rb1.x28 = receiverPtr ∧
          (rb1.x1.truncate 32 != 0#32) = evalIsSelfSend sd recipientName senderName ∧ SimdCsEq rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spF innerNeed ∗ ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x28 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗ ptsToUninit (spF + 0x38#64) 0x548 ∗
        TryDecSavedGprs spF rb0 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗ ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32) := by
  intro spF innerNeed; unfold ReachesAt
  rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven1e0 := hpl.no_veneers tryDecryptWithStateAtom.id 0x1e0
  have hrB : rbB = { rbB with sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64, x21 := statePtr, x22 := smPtr, x23 := spF + 0x500#64, x28 := receiverPtr } := by
    rcases rbB with ⟨⟩; dsimp only [spF] at hb_sp hb_29 hb_19 hb_20 hb_21 hb_22 hb_23 hb_28 ⊢
    rw [hb_sp, hb_29, hb_19, hb_20, hb_21, hb_22, hb_23, hb_28]
  rw [congrArg regsOwn hrB]
  have hself : evalIsSelfSend sd recipientName senderName =
      isSameAccountBool localIk recipientName remoteIk senderName := by simp [evalIsSelfSend, hlik, hemp, hrik]
  rw [hself]; dsimp only [RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
  sym_open_inv as ⟨pad22, _, hpad22, _⟩
  rw [show (spF + 0x190#64) + 1#64 = spF + 0x191#64 by bv_omega,
      show (spF + 0x190#64) + 2#64 = spF + 0x192#64 by bv_omega,
      show (spF + 0x190#64) + 34#64 = spF + 0x1b2#64 by bv_omega]
  have hmerge34 : (ptsToU8 (spF + 0x190#64) .full 0#8 ∗ ptsToU8 (spF + 0x191#64) .full 1#8 ∗
        ptsTo (spF + 0x192#64) .full remoteIk.publicKey.bytes.toList) =
      ptsTo (spF + 0x190#64) .full (0#8 :: 1#8 :: remoteIk.publicKey.bytes.toList) := by
    dsimp only [ptsToU8]
    have s1 := ptsTo_append (addr := spF + 0x191#64) (dq := .full) (bs1 := [1#8])
      (bs2 := remoteIk.publicKey.bytes.toList) (by simp [remoteIk.publicKey.bytes.toList_length])
    have s0 := ptsTo_append (addr := spF + 0x190#64) (dq := .full) (bs1 := [0#8])
      (bs2 := 1#8 :: remoteIk.publicKey.bytes.toList) (by simp [remoteIk.publicKey.bytes.toList_length])
    rw [show (spF + 0x191#64) + BitVec.ofNat 64 [1#8].length = spF + 0x192#64 by dsimp; bv_omega] at s1
    rw [show (spF + 0x190#64) + BitVec.ofNat 64 [0#8].length = spF + 0x191#64 by dsimp; bv_omega] at s0
    dsimp only [List.cons_append, List.nil_append] at s0 s1; rw [← s1, ← s0]
  refine reaches_apply_sub (Entails.of_eq hmerge34) (by sep_frame; exact Entails.rfl) ?_
  rcases list_len32_elems remoteIk.publicKey.bytes.toList_length with
    ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
     r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, hrBs⟩
  rw [hrBs]; sym_steps to 0x19c
  dsimp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice, List.drop, List.take, List.cons_append, List.nil_append]
  sym_steps to 0x1a4
  repeat rw [leBytes64_word64_eq]
  dsimp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice, List.drop, List.take, List.cons_append, List.nil_append]
  sym_steps to 0x1e0
  have htrunc8 : ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).truncate 8 = b := by intro b; bv_omega
  dsimp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice, List.drop, List.take, List.cons_append, List.nil_append]
  (repeat rw [extr8_word64]); (repeat rw [word64_trunc8_eq]); (repeat rw [leBytes64_word64_eq])
  dsimp only [List.drop, List.take, List.headD, List.cons_append, List.nil_append]
  rw [leBytes32_word32_eq]
  rw [show BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 16 (BitVec.zeroExtend 64 (word16OfBytesLE [r4, r5] 0)))) =
    (BitVec.zeroExtend 64 (word16OfBytesLE [r4, r5] 0)).truncate 16 by bv_omega, leBytes16_word16_eq]
  dsimp only [List.drop, List.take]
  rw [htrunc8, htrunc8]
  rw [show (spF + 1408#64) - 128#64 = spF + 0x500#64 by bv_omega]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpack_loc : ptsTo (spF + 0x500#64) .full localIk.publicKey.bytes.toList ⊢ IdentityKeyAt (spF + 0x500#64) .full localIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hpack_rem :
      (ptsTo (spF + 0x38#64) .full [r0, r1, r2, r3] ∗ ptsTo (spF + 0x3c#64) .full [r4, r5] ∗
        ptsTo (spF + 0x3e#64) .full [r6] ∗ ptsTo (spF + 0x3f#64) .full [r7, r8, r9, r10, r11, r12, r13, r14] ∗
        ptsTo (spF + 0x47#64) .full [r15, r16, r17, r18, r19, r20, r21, r22] ∗
        ptsTo (spF + 0x4f#64) .full [r23, r24, r25, r26, r27, r28, r29, r30] ∗
        ptsTo (spF + 0x57#64) .full [r31]) ⊢
      IdentityKeyAt (spF + 0x38#64) .full remoteIk := by
    dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj, hrBs]
    have s6 := ptsTo_append (addr := spF + 0x4f#64) (dq := .full) (bs1 := [r23, r24, r25, r26, r27, r28, r29, r30]) (bs2 := [r31]) (by simp)
    have s5 := ptsTo_append (addr := spF + 0x47#64) (dq := .full) (bs1 := [r15, r16, r17, r18, r19, r20, r21, r22]) (bs2 := [r23, r24, r25, r26, r27, r28, r29, r30] ++ [r31]) (by simp)
    have s4 := ptsTo_append (addr := spF + 0x3f#64) (dq := .full) (bs1 := [r7, r8, r9, r10, r11, r12, r13, r14]) (bs2 := [r15, r16, r17, r18, r19, r20, r21, r22] ++ ([r23, r24, r25, r26, r27, r28, r29, r30] ++ [r31])) (by simp)
    have s3 := ptsTo_append (addr := spF + 0x3e#64) (dq := .full) (bs1 := [r6]) (bs2 := [r7, r8, r9, r10, r11, r12, r13, r14] ++ ([r15, r16, r17, r18, r19, r20, r21, r22] ++ ([r23, r24, r25, r26, r27, r28, r29, r30] ++ [r31]))) (by simp)
    have s2 := ptsTo_append (addr := spF + 0x3c#64) (dq := .full) (bs1 := [r4, r5]) (bs2 := [r6] ++ ([r7, r8, r9, r10, r11, r12, r13, r14] ++ ([r15, r16, r17, r18, r19, r20, r21, r22] ++ ([r23, r24, r25, r26, r27, r28, r29, r30] ++ [r31])))) (by simp)
    have s1 := ptsTo_append (addr := spF + 0x38#64) (dq := .full) (bs1 := [r0, r1, r2, r3]) (bs2 := [r4, r5] ++ ([r6] ++ ([r7, r8, r9, r10, r11, r12, r13, r14] ++ ([r15, r16, r17, r18, r19, r20, r21, r22] ++ ([r23, r24, r25, r26, r27, r28, r29, r30] ++ [r31]))))) (by simp)
    rw [show ([r23, r24, r25, r26, r27, r28, r29, r30] : List (BitVec 8)).length = 8 from rfl, show (spF + 0x4f#64) + 8#64 = spF + 0x57#64 by bv_omega] at s6
    rw [show ([r15, r16, r17, r18, r19, r20, r21, r22] : List (BitVec 8)).length = 8 from rfl, show (spF + 0x47#64) + 8#64 = spF + 0x4f#64 by bv_omega] at s5
    rw [show ([r7, r8, r9, r10, r11, r12, r13, r14] : List (BitVec 8)).length = 8 from rfl, show (spF + 0x3f#64) + 8#64 = spF + 0x47#64 by bv_omega] at s4
    rw [show ([r6] : List (BitVec 8)).length = 1 from rfl, show (spF + 0x3e#64) + 1#64 = spF + 0x3f#64 by bv_omega] at s3
    rw [show ([r4, r5] : List (BitVec 8)).length = 2 from rfl, show (spF + 0x3c#64) + 2#64 = spF + 0x3e#64 by bv_omega] at s2
    rw [show ([r0, r1, r2, r3] : List (BitVec 8)).length = 4 from rfl, show (spF + 0x38#64) + 4#64 = spF + 0x3c#64 by bv_omega] at s1
    refine Entails.of_eq ?_
    change _ = ptsTo (spF + 0x38#64) .full ([r0, r1, r2, r3] ++ ([r4, r5] ++ ([r6] ++ ([r7, r8, r9, r10, r11, r12, r13, r14] ++ ([r15, r16, r17, r18, r19, r20, r21, r22] ++ ([r23, r24, r25, r26, r27, r28, r29, r30] ++ [r31]))))))
    conv_rhs => rw [s1, s2, s3, s4, s5, s6]
  refine reaches_apply_sub hpack_loc (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_rem (by sep_frame; exact Entails.rfl) ?_
  sym_call (pext.identity_key_same_account_ok (spF + 0x500#64) receiverPtr (spF + 0x38#64) senderPtr
    .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32)
  have hsC := simdCsEq_call hsB ‹CalleeSavedPreserved _ _›
  sym_steps to 0x1e8; sym_bind_regs rb1; have hs1 := simdCsEq_upd hsC rfl
  dsimp only [IdentityKeyAt, PublicKeyAt]; sym_open_inv as ⟨_, _⟩
  refine reaches_forget_ptsTo (spF + 0x38#64) 32 (by sep_frame; exact Entails.rfl) remoteIk.publicKey.bytes.toList_length ?_
  refine reaches_merge_uninit (spF + 0x38#64) 32 0x108 (by decide) (by rw [show (spF + 0x38#64) + 32#64 = spF + 0x58#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x160#64) 0x128 8 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x168#64) 0x130 1 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x38#64) 0x131 0x27 (by decide) (by rw [show (spF + 0x38#64) + 0x131#64 = spF + 0x169#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x190#64) 0x158 34 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x1b2#64) 0x17a 22 (by decide) (by bv_omega) hpad22 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x38#64) 0x190 0x208 (by decide) (by rw [show (spF + 0x38#64) + 0x190#64 = spF + 0x1c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x3d0#64) 0x398 4 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x3d4#64) 0x39c 2 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x38#64) 0x39e 0x12a (by decide) (by rw [show (spF + 0x38#64) + 0x39e#64 = spF + 0x3d6#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x500#64) 0x4c8 32 (by decide) (by bv_omega) localIk.publicKey.bytes.toList_length (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x38#64) 0x4e8 0x60 (by decide) (by rw [show (spF + 0x38#64) + 0x4e8#64 = spF + 0x520#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have h24_1 : rb1.x24.truncate 8 = messageTypeByte msgType := by simpa [rb1] using ha_24
  have h26_1 : rb1.x26.truncate 8 = sessType.truncate 8 := by simpa [rb1] using ha_26
  have hx0_ret : _ = if isSameAccountBool localIk recipientName remoteIk senderName then 1#64 else 0#64 := ‹_›
  dsimp only [TryDecSavedGprs]; sym_pack_post [rb1]
  rw [hx0_ret]; cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
private theorem try_decrypt_self_send_remote_ik {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (hpl : CliHrmPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 rbB : MachineRegs) (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData) (localIk : IdentityKey)
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik : decodeIdentityKey sd.localIdentityPublic = .ok localIk)
    (hsp_bound : 1504 ≤ rb0.sp.toNat)
    (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64)
    (hb_sp : rbB.sp = rb0.sp - 0x5e0#64) (hb_29 : rbB.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hb_19 : rbB.x19 = sretPtr) (hb_20 : rbB.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hb_21 : rbB.x21 = statePtr) (hb_22 : rbB.x22 = smPtr)
    (hb_23 : rbB.x23 = (rb0.sp - 0x5e0#64) + 0x500#64)
    (ha_24 : rbB.x24.truncate 8 = messageTypeByte msgType)
    (ha_26 : rbB.x26.truncate 8 = sessType.truncate 8)
    (hb_28 : rbB.x28 = receiverPtr) (hsB : SimdCsEq rb0 rbB) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x0a0#64)
      (pl.atomAddr tryDecryptWithStateAtom.id + 0x1e8#64)
      (ctx ∗ regsOwn rbB ∗ StackBelow spF innerNeed ∗
        ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x28 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
        RemoteIkResultOwn m.Block (spF + 0x190#64) .full
          (if sd.remoteIdentityPublic.isEmpty then .ok none
           else (decodeIdentityKey sd.remoteIdentityPublic).map some) ∗
        ptsToUninit (spF + 0x1c8#64) 0x338 ∗
        ptsTo (spF + 0x500#64) .full localIk.publicKey.bytes.toList ∗
        ptsToUninit (spF + 0x520#64) 0x60 ∗
        TryDecSavedGprs spF rb0 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
      (∃ₛ rb1 : MachineRegs,
        ⌜1504 ≤ rb0.sp.toNat ∧ spF.toNat % 16 = 0 ∧ spF.toNat + 1504 ≤ 2 ^ 64 ∧
          rb1.sp = spF ∧ rb1.x29 = spF + 0x580#64 ∧
          rb1.x19 = sretPtr ∧ rb1.x20 = spF + 0x140#64 ∧ rb1.x21 = statePtr ∧
          rb1.x22 = smPtr ∧ rb1.x23 = spF + 0x500#64 ∧
          rb1.x24.truncate 8 = messageTypeByte msgType ∧
          rb1.x26.truncate 8 = sessType.truncate 8 ∧ rb1.x28 = receiverPtr ∧
          (rb1.x1.truncate 32 != 0#32) = evalIsSelfSend sd recipientName senderName ∧
          SimdCsEq rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spF innerNeed ∗
        ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x28 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗ ptsToUninit (spF + 0x38#64) 0x548 ∗
        TryDecSavedGprs spF rb0 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32) := by
  intro spF innerNeed; unfold ReachesAt
  rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hlog : ctx ⊢ ptsTo (pl.symAddr maxLogLevelFilterSym) .discarded (leBytes64 0#64) := pext.maxLogOff
  have hven1e0 := hpl.no_veneers tryDecryptWithStateAtom.id 0x1e0
  have hrB : rbB = { rbB with sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64, x21 := statePtr, x22 := smPtr, x23 := spF + 0x500#64, x28 := receiverPtr } := by
    rcases rbB with ⟨⟩; dsimp only [spF] at hb_sp hb_29 hb_19 hb_20 hb_21 hb_22 hb_23 hb_28 ⊢
    rw [hb_sp, hb_29, hb_19, hb_20, hb_21, hb_22, hb_23, hb_28]
  rw [congrArg regsOwn hrB]
  by_cases hemp : sd.remoteIdentityPublic.isEmpty
  · have hself : evalIsSelfSend sd recipientName senderName = false := by simp [evalIsSelfSend, hlik, hemp]
    rw [hself]; simp only [hemp, ↓reduceIte, RemoteIkResultOwn]; sym_open_inv as ⟨pad54, _, hpad54⟩
    rw [show (spF + 0x190#64) + 1#64 = spF + 0x191#64 by bv_omega, show (spF + 0x190#64) + 2#64 = spF + 0x192#64 by bv_omega]
    refine reaches_with_maxLogOff hlog (by sep_frame; exact Entails.rfl) fun hlog_va => ?_
    dsimp only [maxLogLevelFilterSym] at hlog_va ⊢; sym_steps to 0x1e8; refine reaches_clear_discarded hlog ?_
    sym_bind_regs rb1; have hs1 := simdCsEq_v8_15 hsB
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x160#64) 0x128 8 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x168#64) 0x130 1 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x38#64) 0x131 0x27 (by decide) (by rw [show (spF + 0x38#64) + 0x131#64 = spF + 0x169#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x190#64) 0x158 1 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x191#64) 0x159 1 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x192#64) 0x15a 54 (by decide) (by bv_omega) hpad54 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x38#64) 0x190 0x208 (by decide) (by rw [show (spF + 0x38#64) + 0x190#64 = spF + 0x1c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x3d0#64) 0x398 4 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x3d4#64) 0x39c 2 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x38#64) 0x39e 0x2a (by decide) (by rw [show (spF + 0x38#64) + 0x39e#64 = spF + 0x3d6#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x400#64) 0x3c8 8 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x408#64) 0x3d0 8 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x38#64) 0x3d8 0xf0 (by decide) (by rw [show (spF + 0x38#64) + 0x3d8#64 = spF + 0x410#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (bs := Carbon.Pure.writeSlice localIk.publicKey.bytes.toList 0 (leBytes64 (spF + 0x400#64))) (spF + 0x38#64) (spF + 0x500#64) 0x4c8 32 (by decide) (by bv_omega) (by unfold Carbon.Pure.writeSlice; simp [localIk.publicKey.bytes.toList_length, leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x38#64) 0x4e8 0x60 (by decide) (by rw [show (spF + 0x38#64) + 0x4e8#64 = spF + 0x520#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    have h24_1 : rb1.x24.truncate 8 = messageTypeByte msgType := by simpa [rb1] using ha_24
    have h26_1 : rb1.x26.truncate 8 = sessType.truncate 8 := by simpa [rb1] using ha_26
    dsimp only [TryDecSavedGprs]; sym_pack_post [rb1]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    cases hrik : decodeIdentityKey sd.remoteIdentityPublic with
    | error errR =>
      have hself : evalIsSelfSend sd recipientName senderName = false := by simp [evalIsSelfSend, hlik, hemp, hrik]
      rw [hself]; dsimp only [Except.map, RemoteIkResultOwn]; sym_open_inv as ⟨pad7, tail32, w0, w1, _, hpad7, htail32⟩
      rw [show (spF + 0x190#64) + 1#64 = spF + 0x191#64 by bv_omega,
          show (spF + 0x190#64) + 8#64 = spF + 0x198#64 by bv_omega,
          show (spF + 0x190#64) + 16#64 = (spF + 0x198#64) + 8#64 by bv_omega,
          show (spF + 0x190#64) + 24#64 = spF + 0x1a8#64 by bv_omega]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x198#64) w0 w1)]
      refine reaches_with_maxLogOff hlog (by sep_frame; exact Entails.rfl) fun hlog_va => ?_
      dsimp only [maxLogLevelFilterSym] at hlog_va ⊢; sym_steps to 0x1e8; refine reaches_clear_discarded hlog ?_
      sym_bind_regs rb1; have hs1 := simdCsEq_v8_15 hsB
      refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x190#64) 0x158 1 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x191#64) 0x159 7 (by decide) (by bv_omega) hpad7 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x198#64) 0x160 16 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x1a8#64) 0x170 32 (by decide) (by bv_omega) htail32 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x38#64) 0x190 0x238 (by decide) (by rw [show (spF + 0x38#64) + 0x190#64 = spF + 0x1c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x400#64) 0x3c8 8 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x408#64) 0x3d0 8 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x38#64) 0x3d8 0xf0 (by decide) (by rw [show (spF + 0x38#64) + 0x3d8#64 = spF + 0x410#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_absorb_ptsTo (bs := Carbon.Pure.writeSlice localIk.publicKey.bytes.toList 0 (leBytes64 (spF + 0x400#64))) (spF + 0x38#64) (spF + 0x500#64) 0x4c8 32 (by decide) (by bv_omega) (by unfold Carbon.Pure.writeSlice; simp [localIk.publicKey.bytes.toList_length, leBytes64]) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x38#64) 0x4e8 0x60 (by decide) (by rw [show (spF + 0x38#64) + 0x4e8#64 = spF + 0x520#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      have h24_1 : rb1.x24.truncate 8 = messageTypeByte msgType := by simpa [rb1] using ha_24
      have h26_1 : rb1.x26.truncate 8 = sessType.truncate 8 := by simpa [rb1] using ha_26
      dsimp only [TryDecSavedGprs]; sym_pack_post [rb1]
    | ok remoteIk =>
      rw [← congrArg regsOwn hrB]
      exact try_decrypt_self_send_remote_ok m F K pops hpl hcode pext rb0 rbB sretPtr statePtr senderPtr
        receiverPtr smPtr dqS dqR sd localIk remoteIk msgType sessType senderName senderDev32 recipientName
        recipientDev32 hlik hemp hrik hsp_bound hsp_al hsp_top hb_sp hb_29 hb_19 hb_20 hb_21 hb_22 hb_23 ha_24 ha_26 hb_28 hsB

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
theorem try_decrypt_compute_self_send {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (hpl : CliHrmPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 : MachineRegs) (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hsp_al0 : rb0.sp.toNat % 16 = 0) (hx0 : rb0.x0 = sretPtr) (hx1 : rb0.x1 = statePtr)
    (hx2 : rb0.x2 = senderPtr) (hx3 : rb0.x3 = receiverPtr) (hx4 : rb0.x4 = smPtr)
    (hx5 : rb0.x5.truncate 8 = messageTypeByte msgType) (hx6 : rb0.x6 = sessType)
    (hloc_len : sd.localIdentityPublic.length < 2 ^ 63) (hrem_len : sd.remoteIdentityPublic.length < 2 ^ 63) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id) (pl.atomAddr tryDecryptWithStateAtom.id + 0x1e8#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
      (∃ₛ rb1 : MachineRegs,
        ⌜1504 ≤ rb0.sp.toNat ∧ spF.toNat % 16 = 0 ∧ spF.toNat + 1504 ≤ 2 ^ 64 ∧
          rb1.sp = spF ∧ rb1.x29 = spF + 0x580#64 ∧ rb1.x19 = sretPtr ∧ rb1.x20 = spF + 0x140#64 ∧
          rb1.x21 = statePtr ∧ rb1.x22 = smPtr ∧ rb1.x23 = spF + 0x500#64 ∧
          rb1.x24.truncate 8 = messageTypeByte msgType ∧ rb1.x26.truncate 8 = sessType.truncate 8 ∧
          rb1.x28 = receiverPtr ∧ (rb1.x1.truncate 32 != 0#32) = evalIsSelfSend sd recipientName senderName ∧
          SimdCsEq rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spF innerNeed ∗
        ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x28 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗ ptsToUninit (spF + 0x38#64) 0x548 ∗
        TryDecSavedGprs spF rb0 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32) := by
  intro spF innerNeed; unfold ReachesAt
  have hlog : ctx ⊢ ptsTo (pl.symAddr maxLogLevelFilterSym) .discarded (leBytes64 0#64) := pext.maxLogOff
  have hven9c := hpl.no_veneers tryDecryptWithStateAtom.id 0x9c
  have hpro := try_decrypt_prologue_local_ik m F K pops hpl hcode pext rb0 sretPtr statePtr senderPtr receiverPtr
    smPtr sd msgType sessType hsp_al0 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hloc_len
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hpro ?_
  sym_open_inv as ⟨rbA, hsp_bound, hsp_al, hsp_top, ha_sp, ha_29, ha_19, ha_20, ha_21, ha_22, ha_23, ha_24, ha_26, ha_28, hsA⟩
  rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hrA : rbA = { rbA with sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64, x21 := statePtr, x22 := smPtr, x23 := spF + 0x500#64, x28 := receiverPtr } := by
    rcases rbA with ⟨⟩; dsimp only at ha_sp ha_29 ha_19 ha_20 ha_21 ha_22 ha_23 ha_28 ⊢
    rw [ha_sp, ha_29, ha_19, ha_20, ha_21, ha_22, ha_23, ha_28]
  rw [congrArg regsOwn hrA]
  cases hlik : decodeIdentityKey sd.localIdentityPublic with
  | error errL =>
    have hself : evalIsSelfSend sd recipientName senderName = false := by simp [evalIsSelfSend, hlik]
    rw [hself]; dsimp only [LocalIkResultOwn]; sym_open_inv as ⟨pad7, tail32, w0, w1, _, hpad7, htail32⟩
    rw [show (spF + 0x190#64) + 1#64 = spF + 0x191#64 by bv_omega,
        show (spF + 0x190#64) + 8#64 = spF + 0x198#64 by bv_omega,
        show (spF + 0x190#64) + 16#64 = (spF + 0x198#64) + 8#64 by bv_omega,
        show (spF + 0x190#64) + 24#64 = spF + 0x1a8#64 by bv_omega]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x198#64) w0 w1)]
    refine reaches_with_maxLogOff hlog (by sep_frame; exact Entails.rfl) fun hlog_va => ?_
    dsimp only [maxLogLevelFilterSym] at hlog_va ⊢; sym_steps to 0x1e8; refine reaches_clear_discarded hlog ?_
    sym_bind_regs rb1; have hs1 := simdCsEq_v8_15 hsA
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x190#64) 0x158 1 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x191#64) 0x159 7 (by decide) (by bv_omega) hpad7 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x198#64) 0x160 16 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x1a8#64) 0x170 32 (by decide) (by bv_omega) htail32 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x38#64) 0x190 0x238 (by decide) (by rw [show (spF + 0x38#64) + 0x190#64 = spF + 0x1c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x400#64) 0x3c8 8 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x408#64) 0x3d0 8 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x38#64) 0x3d8 0xf0 (by decide) (by rw [show (spF + 0x38#64) + 0x3d8#64 = spF + 0x410#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x38#64) (spF + 0x500#64) 0x4c8 8 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x38#64) 0x4d0 0x78 (by decide) (by rw [show (spF + 0x38#64) + 0x4d0#64 = spF + 0x508#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    have h24_1 : rb1.x24.truncate 8 = messageTypeByte msgType := by simpa [rb1] using ha_24
    have h26_1 : rb1.x26.truncate 8 = sessType.truncate 8 := by simpa [rb1] using ha_26
    dsimp only [TryDecSavedGprs]; sym_pack_post [rb1]
  | ok localIk =>
    dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt]; sym_open_inv as ⟨pad23, _, hpad23, _⟩
    rw [show (spF + 0x190#64) + 1#64 = spF + 0x191#64 by bv_omega, show (spF + 0x190#64) + 33#64 = spF + 0x1b1#64 by bv_omega]
    rcases list_len32_elems localIk.publicKey.bytes.toList_length with
      ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15,
       l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, hlBs⟩
    rw [hlBs]; sym_steps to 0x078; dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
    rw [leBytes32_word32_eq, show (spF + 456#64) + 828#64 = spF + 0x504#64 by bv_omega]
    dsimp only [List.drop, List.take]
    have hsplit504 : ptsToUninit (spF + 0x504#64) 0x7c = (ptsToUninit (spF + 0x504#64) 3 ∗ ptsToUninit (spF + 0x507#64) 0x79) := by
      have s := ptsToUninit_add (addr := spF + 0x504#64) (m := 3) (n := 0x79) (by decide)
      rw [show (spF + 0x504#64) + BitVec.ofNat 64 3 = spF + 0x507#64 by bv_omega] at s; exact s
    sep_rw [Entails.of_eq hsplit504]
    refine reaches_mat_uninit (spF + 0x504#64) 3 (by sep_frame; exact Entails.rfl) fun u3 hu3 => ?_
    obtain ⟨u4, u5, u6, rfl⟩ : ∃ u4 u5 u6, u3 = [u4, u5, u6] := by
      match u3 with
      | [u4, u5, u6] => exact ⟨u4, u5, u6, rfl⟩
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hu3
    have hmerge7 : (ptsTo (spF + 0x500#64) .full [l0, l1, l2, l3] ∗ ptsTo (spF + 0x504#64) .full [u4, u5, u6]) =
        ptsTo (spF + 0x500#64) .full [l0, l1, l2, l3, u4, u5, u6] := by
      have s := (ptsTo_append (addr := spF + 0x500#64) (dq := .full) (bs1 := [l0, l1, l2, l3]) (bs2 := [u4, u5, u6]) (by simp)).symm
      rw [show ([l0, l1, l2, l3] : List (BitVec 8)).length = 4 from rfl, show (spF + 0x500#64) + 4#64 = spF + 0x504#64 by bv_omega] at s; exact s
    sep_rw [Entails.of_eq hmerge7]; sym_steps to 0x09c
    simp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice, List.drop, List.take,
      show ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).truncate 8 = b by intro b; bv_omega]
    try rw [leBytes32_word32_eq]
    repeat rw [leBytes64_word64_eq]
    dsimp only [List.drop, List.take]
    try rw [show ((spF + 0x507#64) + 8#64) + 8#64 = spF + 0x517#64 by bv_omega]
    try rw [show (spF + 0x507#64) + 8#64 = spF + 0x50f#64 by bv_omega]
    try rw [show (spF + 0x507#64) + 25#64 = spF + 0x520#64 by bv_omega]
    have hmerge500 :
        (ptsTo (spF + 0x500#64) .full [l0, l1, l2, l3, l4, l5, l6] ∗
          ptsTo (spF + 0x507#64) .full [l7, l8, l9, l10, l11, l12, l13, l14] ∗
          ptsTo (spF + 0x50f#64) .full [l15, l16, l17, l18, l19, l20, l21, l22] ∗
          ptsTo (spF + 0x517#64) .full [l23, l24, l25, l26, l27, l28, l29, l30] ∗
          ptsTo (spF + 0x51f#64) .full [l31]) ⊢
        ptsTo (spF + 0x500#64) .full localIk.publicKey.bytes.toList := by
      rw [hlBs]
      have s4 := ptsTo_append (addr := spF + 0x517#64) (dq := .full) (bs1 := [l23, l24, l25, l26, l27, l28, l29, l30]) (bs2 := [l31]) (by simp)
      have s3 := ptsTo_append (addr := spF + 0x50f#64) (dq := .full) (bs1 := [l15, l16, l17, l18, l19, l20, l21, l22]) (bs2 := [l23, l24, l25, l26, l27, l28, l29, l30] ++ [l31]) (by simp)
      have s2 := ptsTo_append (addr := spF + 0x507#64) (dq := .full) (bs1 := [l7, l8, l9, l10, l11, l12, l13, l14]) (bs2 := [l15, l16, l17, l18, l19, l20, l21, l22] ++ ([l23, l24, l25, l26, l27, l28, l29, l30] ++ [l31])) (by simp)
      have s1 := ptsTo_append (addr := spF + 0x500#64) (dq := .full) (bs1 := [l0, l1, l2, l3, l4, l5, l6]) (bs2 := [l7, l8, l9, l10, l11, l12, l13, l14] ++ ([l15, l16, l17, l18, l19, l20, l21, l22] ++ ([l23, l24, l25, l26, l27, l28, l29, l30] ++ [l31]))) (by simp)
      rw [show ([l23, l24, l25, l26, l27, l28, l29, l30] : List (BitVec 8)).length = 8 from rfl, show (spF + 0x517#64) + 8#64 = spF + 0x51f#64 by bv_omega] at s4
      rw [show ([l15, l16, l17, l18, l19, l20, l21, l22] : List (BitVec 8)).length = 8 from rfl, show (spF + 0x50f#64) + 8#64 = spF + 0x517#64 by bv_omega] at s3
      rw [show ([l7, l8, l9, l10, l11, l12, l13, l14] : List (BitVec 8)).length = 8 from rfl, show (spF + 0x507#64) + 8#64 = spF + 0x50f#64 by bv_omega] at s2
      rw [show ([l0, l1, l2, l3, l4, l5, l6] : List (BitVec 8)).length = 7 from rfl, show (spF + 0x500#64) + 7#64 = spF + 0x507#64 by bv_omega] at s1
      refine Entails.of_eq ?_
      change _ = ptsTo (spF + 0x500#64) .full ([l0, l1, l2, l3, l4, l5, l6] ++ ([l7, l8, l9, l10, l11, l12, l13, l14] ++ ([l15, l16, l17, l18, l19, l20, l21, l22] ++ ([l23, l24, l25, l26, l27, l28, l29, l30] ++ [l31]))))
      conv_rhs => rw [s1, s2, s3, s4]
    refine reaches_apply_sub hmerge500 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (spF + 0x190#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_absorb_ptsTo (spF + 0x190#64) (spF + 0x191#64) 1 32 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x190#64) (spF + 0x1b1#64) 33 23 (by decide) (by bv_omega) hpad23 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x1c8#64) (spF + 0x450#64) 0x288 8 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_absorb_ptsTo (spF + 0x1c8#64) (spF + 0x458#64) 0x290 1 (by decide) (by bv_omega) rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1c8#64) 0x291 0xa7 (by decide) (by rw [show (spF + 0x1c8#64) + 0x291#64 = spF + 0x459#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    have hsret_al8 : (spF + 0x190#64).toNat % 8 = 0 := by bv_omega
    sym_call (pext.session_state_remote_ik_ok (spF + 0x190#64) statePtr .full sd)
    have hsB_ret := simdCsEq_call hsA ‹CalleeSavedPreserved _ _›
    sym_bind_regs rbB; have hsB : SimdCsEq rb0 rbB := simdCsEq_v8_15 hsB_ret
    exact Reaches.mono_pre (by sep_frame) (try_decrypt_self_send_remote_ik m F K pops hpl hcode pext rb0 rbB
      sretPtr statePtr senderPtr receiverPtr smPtr dqS dqR sd localIk msgType sessType
      senderName senderDev32 recipientName recipientDev32 hlik hsp_bound hsp_al hsp_top
      rfl rfl rfl rfl rfl rfl rfl ha_24 ha_26 rfl hsB)

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a
