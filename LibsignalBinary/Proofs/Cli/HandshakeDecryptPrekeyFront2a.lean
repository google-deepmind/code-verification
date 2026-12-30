/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import ProofLib.Core.V5
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `message_decrypt_prekey` Stage A Part 2a (`Cli.HandshakeDecryptPrekeyFront2a`)

ProofLib V5 proof of `promote_matching_session` (`b103`), string error bridges (`b125`, `b197`),
and `remote_identity_key` + `PublicKey::eq` (`b110..b112`, `b190..b192`) into Stage B (`b243`)
or prekey loading (`b173`) for `message_decrypt_prekey<handshake::Coins>`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a

open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64 (leBytes16 leBytes32 leBytes64 word16OfBytesLE word32OfBytesLE word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left sepImp_intro
  ptsTo_append ptsTo_nil ptsTo_va_bound
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (
  cliHsMsgDecryptPrekey_hints cliHsMsgDecryptPrekey_l1
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey SignalProtocolError)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_83Atom lanon_f338034f43cf1bed19add95adef97012_83AtomId
  lanon_f338034f43cf1bed19add95adef97012_86Atom lanon_f338034f43cf1bed19add95adef97012_86AtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord isSpeCopyTag
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData
  SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (sessionStructure_eq_head_tail320)
open LibsignalBinary.Proofs.Protocol.TripleRatchetV1Common (sessionStructureOwn_remIk_len_lt)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeySignalMessageOwn PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom preKeyStoreVtAtom identityStoreVtAtom
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey BoxSliceRegsOwn RemoteIkResultOwn PromoteMatchingResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (publicKeySerializeSpec publicKeyEqSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateRemoteIkSpec sessionRecordPromoteMatchingSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ParseAlloc (strToOwnedSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (str_to_owned_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (hrm_ctx_lanon_83 hrm_ctx_lanon_86)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (
  MdpEnv MdpHab MdpArgs MdpArgsValid
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps
  mdpCheckCalleeGpr mdpCheckCalleeSret mdpRegsOfGprs mdpRegsOfSret
  mdp_wp_abi_0 mdp_wp_abi_1 mdp_wp_abi_2 mdp_wp_abi_sret
  mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load
  sepImp_mp_swap ab0_bound ab0_mod8
  u_split u_split_ab split_ptsTo_word32 forget_ptsTo_len u_reclaim8
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  HeldCtx MdpPpiEnv MdpPpiFutErrOwn MdpPpiStackErrOwn
  u_reclaim1 sepImp_mp_pair word64_append_left spe_withString_sret_wand spe_withString_tail40_words
  mdp_ppi_err_from_b235 mdp_ppi_ok_from_b235
)

/-! ## 1. `MdpPko20Match`, Pure Byte/Word Helpers, & Spatial Helpers -/

/-- `rfl`-aligned with `HandshakeDecryptPrekey3a1.MdpPkoValid`: relates the 20-byte `PreKeyOffsets`
payload at `a.futPtr + 0x258` (`b243`) to `(kyberUsedOpt, opkUsedOpt)`. -/
@[expose] def MdpPko20Match
    (kyberUsedOpt : Option (BitVec 32 × BitVec 32))
    (opkUsedOpt : Option (BitVec 32))
    (pko20 : List (BitVec 8)) : Prop :=
  pko20.length = 20 ∧
  match kyberUsedOpt with
  | none => word32OfBytesLE pko20 0 = 2#32
  | some (kpkId, spkId) =>
    (match opkUsedOpt with
     | none => word32OfBytesLE pko20 0 = 0#32
     | some opkId =>
       word32OfBytesLE pko20 0 = 1#32 ∧ word32OfBytesLE (pko20.drop 4) 0 = opkId) ∧
    word32OfBytesLE (pko20.drop 8) 0 = 1#32 ∧
    word32OfBytesLE (pko20.drop 12) 0 = kpkId ∧
    word32OfBytesLE (pko20.drop 16) 0 = spkId

theorem word32_append_left (w : BitVec 32) (rest : List (BitVec 8)) :
    word32OfBytesLE (leBytes32 w ++ rest) 0 = w := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 w ++ rest) 0) = leBytes32 w := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using
    congrArg (fun bs => word32OfBytesLE bs 0) h

theorem pair32_word64_bytes (lo hi : BitVec 32) :
    let w := lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)
    w.truncate 32 = lo ∧ (w >>> 32).truncate 32 = hi ∧
    leBytes64 w = leBytes32 lo ++ leBytes32 hi := by
  dsimp only
  have hlo : (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)).truncate 32 = lo := by bv_solve
  have hhi : ((lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = hi := by bv_solve
  refine ⟨hlo, hhi, ?_⟩
  set w := lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)
  have hb : leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) = leBytes64 w := by
    unfold leBytes32 leBytes64
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_solve
  rw [← hb, hlo, hhi]

theorem pko20_words (d0 d1 d2 d3 d4 : BitVec 32) :
    let pko := leBytes32 d0 ++ (leBytes32 d1 ++ (leBytes32 d2 ++ (leBytes32 d3 ++ leBytes32 d4)))
    pko.length = 20 ∧
    word32OfBytesLE pko 0 = d0 ∧
    word32OfBytesLE (pko.drop 4) 0 = d1 ∧
    word32OfBytesLE (pko.drop 8) 0 = d2 ∧
    word32OfBytesLE (pko.drop 12) 0 = d3 ∧
    word32OfBytesLE (pko.drop 16) 0 = d4 := by
  have hd4 : ∀ (x : BitVec 32) (r : List (BitVec 8)), (leBytes32 x ++ r).drop 4 = r :=
    fun x r => @List.drop_left _ (leBytes32 x) r
  dsimp only; refine ⟨by simp, word32_append_left _ _, ?_, ?_, ?_, ?_⟩
  · rw [hd4]; exact word32_append_left _ _
  · rw [← @List.drop_drop _ 4 4, hd4, hd4]; exact word32_append_left _ _
  · rw [← @List.drop_drop _ 8 4, hd4, ← @List.drop_drop _ 4 4, hd4, hd4]; exact word32_append_left _ _
  · rw [← @List.drop_drop _ 12 4, hd4, ← @List.drop_drop _ 8 4, hd4, ← @List.drop_drop _ 4 4, hd4, hd4]
    simpa only [List.append_nil] using word32_append_left d4 []

theorem spe_copy20_sret_wand (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (tail40 : List (BitVec 8))
    (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64) (hlen : tail40.length = 40) :
    emp ⊢ ((ptsToU64 sretPtr .full (speTagBaseWord + 20#64) ∗
      ptsTo (sretPtr + 8#64) .full tail40) -∗
      SignalProtocolErrorAnyOwn block sretPtr .full) := by
  refine sepImp_intro ?_
  rw [emp_sepConj]
  dsimp only [SignalProtocolErrorAnyOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy 20 tail40))
  dsimp only [SignalProtocolErrorValOwn]
  have htag : isSpeCopyTag 20 = true := by decide
  rw [pure_eq_emp ⟨hsret, htag, hlen⟩, emp_sepConj]; exact Entails.rfl

theorem spe_copy_tail40_words (w0 w1 w2 w3 w4 : BitVec 64) :
    let t40 := leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++ leBytes64 w4)))
    t40.length = 40 ∧
    word64OfBytesLE t40 0 = w0 ∧
    word64OfBytesLE (t40.drop 8) 0 = w1 ∧
    word64OfBytesLE (t40.drop 16) 0 = w2 ∧
    word64OfBytesLE (t40.drop 24) 0 = w3 ∧
    word64OfBytesLE (t40.drop 32) 0 = w4 := by
  have hd8 : ∀ (x : BitVec 64) (r : List (BitVec 8)), (leBytes64 x ++ r).drop 8 = r :=
    fun x r => @List.drop_left _ (leBytes64 x) r
  dsimp only; refine ⟨by simp, word64_append_left _ _, ?_, ?_, ?_, ?_⟩
  · rw [hd8]; exact word64_append_left _ _
  · rw [← @List.drop_drop _ 8 8, hd8, hd8]; exact word64_append_left _ _
  · rw [← @List.drop_drop _ 16 8, hd8, ← @List.drop_drop _ 8 8, hd8, hd8]; exact word64_append_left _ _
  · rw [← @List.drop_drop _ 24 8, hd8, ← @List.drop_drop _ 16 8, hd8, ← @List.drop_drop _ 8 8, hd8, hd8]
    simpa only [List.append_nil] using word64_append_left w4 []

theorem leBytes16_word16_exact {xs : List (BitVec 8)} (h : xs.length = 2) :
    leBytes16 (word16OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega)]; simp [h]

theorem split_ptsTo_word16 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 2 + n) (hbnd : 2 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs =
      (ptsToU16 p .full (word16OfBytesLE bs 0) ∗ ptsTo (p + 2#64) .full (bs.drop 2)) := by
  have htake : bs = bs.take 2 ++ bs.drop 2 := (List.take_append_drop 2 bs).symm
  have htlen : (bs.take 2).length = 2 := by simp [hlen]
  have hdlen : (bs.drop 2).length = n := by simp [hlen]
  conv_lhs => rw [htake]
  rw [ptsTo_append (by rw [htlen, hdlen]; exact hbnd), htlen]
  have hw : word16OfBytesLE (bs.take 2) 0 = word16OfBytesLE bs 0 := by
    have h1 := leBytes16_word16_exact htlen
    have h2 : leBytes16 (word16OfBytesLE bs 0) = bs.take 2 := by
      rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero]
    simpa [AtomSep.Pure.word16OfBytesLE_leBytes16] using
      congrArg (fun l => word16OfBytesLE l 0) (h1.trans h2.symm)
  rw [show p + BitVec.ofNat 64 2 = p + 2#64 from rfl, ← leBytes16_word16_exact htlen, hw]; rfl

theorem split_ptsTo_32_4_2_8_8_8_2 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
       ptsToU16 (p + 4#64) .full (word16OfBytesLE (bs.drop 4) 0) ∗
       ptsToU64 (p + 6#64) .full (word64OfBytesLE (bs.drop 6) 0) ∗
       ptsToU64 (p + 14#64) .full (word64OfBytesLE (bs.drop 14) 0) ∗
       ptsToU64 (p + 22#64) .full (word64OfBytesLE (bs.drop 22) 0) ∗
       ptsToU16 (p + 30#64) .full (word16OfBytesLE (bs.drop 30) 0)) := by
  rw [split_ptsTo_word32 p (n := 28) (by omega),
      split_ptsTo_word16 (p + 4#64) (n := 26) (by simp [hlen]),
      split_ptsTo_word64 ((p + 4#64) + 2#64) (n := 18) (by simp [hlen]),
      split_ptsTo_word64 (((p + 4#64) + 2#64) + 8#64) (n := 10) (by simp [hlen]),
      split_ptsTo_word64 ((((p + 4#64) + 2#64) + 8#64) + 8#64) (n := 2) (by simp [hlen]),
      split_ptsTo_word16 (((((p + 4#64) + 2#64) + 8#64) + 8#64) + 8#64) (n := 0) (by simp [hlen])]
  have hnil : List.drop 2 (List.drop 8 (List.drop 8 (List.drop 8 (List.drop 2 (List.drop 4 bs))))) = [] := by
    simp [hlen]
  rw [hnil, ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

private theorem u_reclaim2 (p : BitVec 64) (v : BitVec 16) :
    ptsToU16 p .full v ⊢ |==> ptsToUninit p 2 :=
  forget_ptsTo_len p (leBytes16 v) 2 rfl

private theorem u_reclaim4 (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 :=
  forget_ptsTo_len p (leBytes32 v) 4 rfl

private theorem uninit_merge (base : BitVec 64) (m n total : Nat)
    (ht : m + n = total := by decide) (hb : total ≤ 2 ^ 64 := by decide) :
    (ptsToUninit base m ∗ ptsToUninit (base + BitVec.ofNat 64 m) n) = ptsToUninit base total := by
  subst ht; exact (AtomSep.ptsToUninit_split base m n hb).symm

private theorem uninit_merge_off (base : BitVec 64) (off m n off2 total : Nat)
    (ho : off + m = off2 := by decide) (ht : m + n = total := by decide)
    (hb : total ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 off) m ∗ ptsToUninit (base + BitVec.ofNat 64 off2) n) =
      ptsToUninit (base + BitVec.ofNat 64 off) total := by
  have haddr : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 m = base + BitVec.ofNat 64 off2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ho]
  rw [← haddr]; exact uninit_merge (base + BitVec.ofNat 64 off) m n total ht hb

private theorem mdpSymAddr_10 (pl : LinkPlacement) :
    mdpSymAddr pl 10 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_83AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem mdpSymAddr_30 (pl : LinkPlacement) :
    mdpSymAddr pl 30 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_86AtomId := by
  dsimp only [mdpSymAddr, cliHsMsgDecryptPrekey_hints, List.find?]
  simp only [beq_self_eq_true]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem ptsTo_discarded_va_bound {p : BitVec 64} {bs : List (BitVec 8)} (hne : bs ≠ []) :
    ptsTo p .discarded bs ⊢ ⌜p.toNat + bs.length ≤ Arm64.USER_VA_LIMIT⌝ ∗ ptsTo p .discarded bs := by
  ipm enter as h
  ipm have [h1, h2] consuming [h] by AtomSep.pers_dup (P := ptsTo p .discarded bs)
  ipm goal split left [h1]
  · ipm goal apply by ptsTo_va_bound (dq := .discarded) hne
    ipm goal exact h1
  · ipm goal exact h2

theorem ctx_dup_proj {ctx A : SepProp} [SepPersistent ctx] (h : ctx ⊢ A) :
    ctx ⊢ ctx ∗ A := by
  ipm enter as hc
  ipm have [h1, h2] consuming [hc] by AtomSep.pers_dup (P := ctx)
  ipm goal split left [h1]; · ipm goal exact h1
  ipm goal apply by h; ipm goal exact h2

private theorem pksm_borrow_base_and_ver {block : BitVec 64 → Nat → SepProp}
    (ptr : BitVec 64) (dq : Dfrac) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ptr dq pm innerAddrs ⊢
      PublicKeyAt (ptr + 0xa8#64) dq pm.baseKey ∗
      ptsToU8 (ptr + 0xf0#64) dq pm.messageVersion ∗
      ((PublicKeyAt (ptr + 0xa8#64) dq pm.baseKey ∗
        ptsToU8 (ptr + 0xf0#64) dq pm.messageVersion) -∗
       PreKeySignalMessageOwn block ptr dq pm innerAddrs) := by
  dsimp only [PreKeySignalMessageOwn]
  refine sepExists_elim fun pad7 => ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  sep_perm

private theorem pksm_borrow_ik {block : BitVec 64 → Nat → SepProp}
    (ptr : BitVec 64) (dq : Dfrac) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8))) :
    PreKeySignalMessageOwn block ptr dq pm innerAddrs ⊢
      PublicKeyAt (ptr + 0xc8#64) dq pm.identityKey.publicKey ∗
      (PublicKeyAt (ptr + 0xc8#64) dq pm.identityKey.publicKey -∗
       PreKeySignalMessageOwn block ptr dq pm innerAddrs) := by
  dsimp only [PreKeySignalMessageOwn, IdentityKeyAt]
  refine sepExists_elim fun pad7 => ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  sep_perm

private theorem sessionStructure_peek_cap {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block p .full sd ⊢
      ∃ₛ cap : BitVec 64,
        ⌜cap ≠ vecNoneNicheWord ∧ sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
        ptsToU64 p .full cap ∗
        (ptsToU64 p .full cap -∗ SessionStructureOwn block p .full sd) := by
  refine Entails.trans (sessionStructureOwn_remIk_len_lt (block := block) (statePtr := p) (sd := sd)) ?_
  refine AtomSep.pure_sepConj_elim_left fun hrem => ?_
  rw [sessionStructure_eq_head_tail320 block p .full sd]
  refine AtomSep.pure_sepConj_elim_left fun hbnd => ?_
  dsimp only [RustVecU8Own]
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun cap => ?_)
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun buf => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (AtomSep.pure_sepConj_elim_left fun hvp => ?_)
  have hcap_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
    rcases hvp with ⟨_, _, hlt, _, _⟩
    dsimp only [vecNoneNicheWord]; bv_omega
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine AtomSep.pure_sepConj_intro_left ⟨hcap_ne, hrem⟩ ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro ?_))
  ipm enter as [[h8, h16, hbuf, htail], h0]
  ipm goal split left []; · ipm goal pure; exact hbnd
  ipm goal split left [h0, h8, h16, hbuf]
  · ipm goal exists cap; ipm goal exists buf
    ipm goal split left []; · ipm goal pure; exact hvp
    ipm frame
  · ipm goal exact htail

/-! ## 2. String Error Bridges (`b197`, `b125`) -/

private theorem mdp_err_str_b197 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {wB0 wD0 : BitVec 64}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    (ha : MdpArgsValid a) (hpa : mallocPhysCost 70 ≤ pa) (hsa : mallocSlotsCost 70 ≤ sa) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpPpiFutErrOwn m a prev curr ∗
     ptsToUninit (ab 0) 0x90 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToUninit (ab 0 + 0xb8#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗
       m.Heap (pa - mallocPhysCost 70) (sa - mallocSlotsCost 70)) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 197
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hsret, hfut, hs0, hs90, hs98, hsb0, hsb8, hsd0, hsd8, hheap, hret]
  have h86_len : lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length = 70 := by decide
  have h86_ne : lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes ≠ [] := by decide
  ipm have [hctx, h86_p] consuming [hctx] by ctx_dup_proj (hrm_ctx_lanon_86 E.hctx)
  ipm have h86_s consuming [h86_p] by Entails.rfl
  ipm have [pure h86_va, h86_s] consuming [h86_s] by ptsTo_discarded_va_bound h86_ne
  have h86_bnd : (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_86Atom.id).toNat +
      lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length ≤ 2 ^ 64 := by
    change _ ≤ 2 ^ 48 at h86_va; omega
  ipm have [hud8_318, hu3f0_890] consuming [hsd8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_24, hu408_878] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 24 0x878 0x408
  v5_ipm_do (prog_enter; prog_steps)
  have h3f0_24 : (ab 0 + 0x3f0#64).toNat + 24 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 24) (by omega)
  have hsym30 : (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 30 =
      pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_86Atom.id := mdpSymAddr_30 pl
  mdp_exec 11, 3, 3, 1,
    str_to_owned_hrm_ok m (ab 0 + 0x3f0#64)
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_86Atom.id) .discarded
      lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes pa sa
      E.hpl E.hctx E.hs.runtimeCtx E.hm E.hs.runtime,
    strToOwnedSpec, [hu3f0_24, h86_s, hheap] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨rfl, hsym30, by rw [h86_len], h3f0_24, h86_bnd, by omega,
              by rw [h86_len]; decide, by rw [h86_len]; exact hpa, by rw [h86_len]; exact hsa⟩
    · ipm frame
  ipm intro pure _r0; ipm intro hstr_post
  ipm have [hvec, _h86_s, hheap'] from hyp hstr_post
  have hh86 : m.Heap (pa - mallocPhysCost lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length)
      (sa - mallocSlotsCost lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes.length) =
      m.Heap (pa - mallocPhysCost 70) (sa - mallocSlotsCost 70) := by rw [h86_len]
  ipm have hheap' consuming [hheap'] by Entails.of_eq hh86
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  let t16 := leBytes64 3#64 ++ leBytes64 wB0
  have ht16 : t16.length = 16 := by simp [t16]
  ipm have hspe_rel consuming [hvec] by
    spe_withString_sret_wand m.Block (ab 0 + 0x3f0#64) (a.futPtr + 0x250#64) 24
      lanon_f338034f43cf1bed19add95adef97012_86Atom.bytes t16 hfut250_48 (by decide) ht16
  ipm have ⟨pure tw0, pure vt16, pure hvt16, htw0, hvt16_pts, hspe_w⟩ from hyp hspe_rel
  have htw0_eq : ptsToU64 (ab 0 + 0x3f0#64) .full tw0 =
      (ptsToU32 (ab 0 + 0x3f0#64) .full (tw0.truncate 32) ∗
       ptsToU32 (ab 0 + 0x3f4#64) .full ((tw0 >>> 32).truncate 32)) := by
    have h := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.ptsToU32_pair_u64 (ab 0 + 0x3f0#64) tw0
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h
  have hvt16_eq : ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full vt16 =
      (ptsToU64 (ab 0 + 0x3f8#64) .full (word64OfBytesLE vt16 0) ∗
       ptsToU64 (ab 0 + 0x400#64) .full (word64OfBytesLE (vt16.drop 8) 0)) := by
    rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega,
        split_ptsTo_word64 (ab 0 + 0x3f8#64) (n := 8) (by omega),
        show (ab 0 + 0x3f8#64) + 8#64 = ab 0 + 0x400#64 by bv_omega,
        split_ptsTo_word64 (ab 0 + 0x400#64) (n := 0) (by simp [hvt16]),
        show List.drop 8 (List.drop 8 vt16) = [] by simp [hvt16], ptsTo_nil, sepConj_emp]
  ipm have [h3f0_lo, h3f4_hi] consuming [htw0] by Entails.of_eq htw0_eq
  ipm have [h3f8_q, h400_q] consuming [hvt16_pts] by Entails.of_eq hvt16_eq
  v5_ipm_do prog_steps_block
  -- Now at b235!
  dsimp only [Val.encodeLE, Val.asInt, Val.as64] at *
  let tail40 := leBytes64 tw0 ++ vt16 ++ t16
  have htl40 : tail40.length = 40 := by simp [tail40, hvt16, ht16]
  have htws := spe_withString_tail40_words tw0 3#64 wB0 hvt16
  have h235 := mdp_ppi_err_from_b235 E ab retPost tailPost a prev curr
    (pa - mallocPhysCost 70) (sa - mallocSlotsCost 70)
    (speTagBaseWord + 24#64) 3#64 a.cxPtr (ab 0 + 3216#64)
    (word64OfBytesLE vt16 0 >>> 32) 0#64
    (((tw0 >>> 32).truncate 32).zeroExtend 64) ((tw0.truncate 32).zeroExtend 64)
    (word64OfBytesLE vt16 0) (tail40 := tail40)
    ha (by decide) (by decide) htl40
    (by rw [htws.1]; bv_solve) (by rw [htws.1]; bv_solve)
    (by rw [htws.2.1]) (by rw [htws.2.1])
    (by rw [htws.2.2.2.1]) (by rw [htws.2.2.2.1]; decide)
  have htag24 : (9223372036854775814#64 + 18#64 : BitVec 64) = speTagBaseWord + 24#64 := by decide
  rw [htag24]
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 235 args) :=
    fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
  ipm update u3f0 consuming [h3f0_lo] by u_reclaim4 _ _
  ipm update u3f4 consuming [h3f4_hi] by u_reclaim4 _ _
  ipm update u3f8 consuming [h3f8_q] by u_reclaim8 _ _
  ipm update u400 consuming [h400_q] by u_reclaim8 _ _
  ipm have u3f0_8 consuming [u3f0, u3f4] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 4 4 0x3f4 8)
  ipm have u3f0_16 consuming [u3f0_8, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
  ipm have u3f0_24 consuming [u3f0_16, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 8 0x400 24)
  ipm have ud8_408 consuming [hud8_318, u3f0_24] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 24 0x3f0 0x330)
  ipm have ud8_ba8 consuming [ud8_408, hu408_878] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x330 0x878 0x408 0xba8)
  have hsb0_eq : ptsToU64 (ab 0 + 0xb0#64) .full wB0 =
      ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) := by rw [htws.2.2.2.2]
  have hsd0_eq : ptsTo (ab 0 + 0xd0#64) .full (leBytes64 (word64OfBytesLE (vt16.drop 8) 0)) =
      ptsToU64 (ab 0 + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) := by
    rw [htws.2.2.1]; rfl
  ipm have hsb0' consuming [hsb0] by Entails.of_eq hsb0_eq
  ipm have hsd0' consuming [H] by Entails.of_eq hsd0_eq
  dsimp only [mdpWpBlock] at h235
  ipm goal apply by h235
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hfut]; · ipm goal exact hfut
  ipm goal split left [hs0, hs90, hs98, hsb0', hsb8, hsd0', ud8_ba8]
  · dsimp only [MdpPpiStackErrOwn]; ipm frame
  ipm goal split left [hspe_w]
  · rw [show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega]; ipm goal exact hspe_w
  ipm goal split left [hheap']; · ipm goal exact hheap'
  ipm goal exact hret

private theorem mdp_err_str_b125 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {wB0 wD0 : BitVec 64}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    (ha : MdpArgsValid a) (hpa : mallocPhysCost 24 ≤ pa) (hsa : mallocSlotsCost 24 ≤ sa) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpPpiFutErrOwn m a prev curr ∗
     ptsToUninit (ab 0) 0x90 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToUninit (ab 0 + 0xb8#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗
     ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit (ab 0) 3200 ∗
       m.Heap (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24)) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 125
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 (a.futPtr + 0x4f2#64)] := by
  ipm enter as [hctx, hsret, hfut, hs0, hs90, hs98, hsb0, hsb8, hsd0, hsd8, hheap, hret]
  have h83_len : lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length = 24 := by decide
  have h83_ne : lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes ≠ [] := by decide
  ipm have [hctx, h83_p] consuming [hctx] by ctx_dup_proj (hrm_ctx_lanon_83 E.hctx)
  ipm have h83_s consuming [h83_p] by Entails.rfl
  ipm have [pure h83_va, h83_s] consuming [h83_s] by ptsTo_discarded_va_bound h83_ne
  have h83_bnd : (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_83Atom.id).toNat +
      lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length ≤ 2 ^ 64 := by
    change _ ≤ 2 ^ 48 at h83_va; omega
  ipm have [hud8_318, hu3f0_890] consuming [hsd8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_24, hu408_878] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 24 0x878 0x408
  v5_ipm_do (prog_enter; prog_steps)
  have h3f0_24 : (ab 0 + 0x3f0#64).toNat + 24 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 24) (by omega)
  have hsym10 : (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (mdpEnvCtx pl ctx m pops sops) 10 =
      pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_83Atom.id := mdpSymAddr_10 pl
  mdp_exec 11, 3, 3, 1,
    str_to_owned_hrm_ok m (ab 0 + 0x3f0#64)
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_83Atom.id) .discarded
      lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes pa sa
      E.hpl E.hctx E.hs.runtimeCtx E.hm E.hs.runtime,
    strToOwnedSpec, [hu3f0_24, h83_s, hheap] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨rfl, hsym10, by rw [h83_len], h3f0_24, h83_bnd, by omega,
              by rw [h83_len]; decide, by rw [h83_len]; exact hpa, by rw [h83_len]; exact hsa⟩
    · ipm frame
  ipm intro pure _r0; ipm intro hstr_post
  ipm have [hvec, _h83_s, hheap'] from hyp hstr_post
  have hh83 : m.Heap (pa - mallocPhysCost lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length)
      (sa - mallocSlotsCost lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes.length) =
      m.Heap (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24) := by rw [h83_len]
  ipm have hheap' consuming [hheap'] by Entails.of_eq hh83
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  let t16 := leBytes64 3#64 ++ leBytes64 wB0
  have ht16 : t16.length = 16 := by simp [t16]
  ipm have hspe_rel consuming [hvec] by
    spe_withString_sret_wand m.Block (ab 0 + 0x3f0#64) (a.futPtr + 0x250#64) 24
      lanon_f338034f43cf1bed19add95adef97012_83Atom.bytes t16 hfut250_48 (by decide) ht16
  ipm have ⟨pure tw0, pure vt16, pure hvt16, htw0, hvt16_pts, hspe_w⟩ from hyp hspe_rel
  have htw0_eq : ptsToU64 (ab 0 + 0x3f0#64) .full tw0 =
      (ptsToU32 (ab 0 + 0x3f0#64) .full (tw0.truncate 32) ∗
       ptsToU32 (ab 0 + 0x3f4#64) .full ((tw0 >>> 32).truncate 32)) := by
    have h := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.ptsToU32_pair_u64 (ab 0 + 0x3f0#64) tw0
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h
  have hvt16_eq : ptsTo ((ab 0 + 0x3f0#64) + 8#64) .full vt16 =
      (ptsToU64 (ab 0 + 0x3f8#64) .full (word64OfBytesLE vt16 0) ∗
       ptsToU64 (ab 0 + 0x400#64) .full (word64OfBytesLE (vt16.drop 8) 0)) := by
    rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega,
        split_ptsTo_word64 (ab 0 + 0x3f8#64) (n := 8) (by omega),
        show (ab 0 + 0x3f8#64) + 8#64 = ab 0 + 0x400#64 by bv_omega,
        split_ptsTo_word64 (ab 0 + 0x400#64) (n := 0) (by simp [hvt16]),
        show List.drop 8 (List.drop 8 vt16) = [] by simp [hvt16], ptsTo_nil, sepConj_emp]
  ipm have [h3f0_lo, h3f4_hi] consuming [htw0] by Entails.of_eq htw0_eq
  ipm have [h3f8_q, h400_q] consuming [hvt16_pts] by Entails.of_eq hvt16_eq
  v5_ipm_do prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64] at *
  let tail40 := leBytes64 tw0 ++ vt16 ++ t16
  have htl40 : tail40.length = 40 := by simp [tail40, hvt16, ht16]
  have htws := spe_withString_tail40_words tw0 3#64 wB0 hvt16
  have h235 := mdp_ppi_err_from_b235 E ab retPost tailPost a prev curr
    (pa - mallocPhysCost 24) (sa - mallocSlotsCost 24)
    (speTagBaseWord + 24#64) 3#64 a.cxPtr (ab 0 + 3216#64)
    (word64OfBytesLE vt16 0 >>> 32) 0#64
    (((tw0 >>> 32).truncate 32).zeroExtend 64) ((tw0.truncate 32).zeroExtend 64)
    (word64OfBytesLE vt16 0) (tail40 := tail40)
    ha (by decide) (by decide) htl40
    (by rw [htws.1]; bv_solve) (by rw [htws.1]; bv_solve)
    (by rw [htws.2.1]) (by rw [htws.2.1])
    (by rw [htws.2.2.2.1]) (by rw [htws.2.2.2.1]; decide)
  have htag24 : (9223372036854775814#64 + 18#64 : BitVec 64) = speTagBaseWord + 24#64 := by decide
  rw [htag24]
  have : ∀ args, AtomSep.IPM.ElimBupd
      (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
        { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 235 args) :=
    fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
  ipm update u3f0 consuming [h3f0_lo] by u_reclaim4 _ _
  ipm update u3f4 consuming [h3f4_hi] by u_reclaim4 _ _
  ipm update u3f8 consuming [h3f8_q] by u_reclaim8 _ _
  ipm update u400 consuming [h400_q] by u_reclaim8 _ _
  ipm have u3f0_8 consuming [u3f0, u3f4] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 4 4 0x3f4 8)
  ipm have u3f0_16 consuming [u3f0_8, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
  ipm have u3f0_24 consuming [u3f0_16, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 8 0x400 24)
  ipm have ud8_408 consuming [hud8_318, u3f0_24] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 24 0x3f0 0x330)
  ipm have ud8_ba8 consuming [ud8_408, hu408_878] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x330 0x878 0x408 0xba8)
  have hsb0_eq : ptsToU64 (ab 0 + 0xb0#64) .full wB0 =
      ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (tail40.drop 32) 0) := by rw [htws.2.2.2.2]
  have hsd0_eq : ptsTo (ab 0 + 0xd0#64) .full (leBytes64 (word64OfBytesLE (vt16.drop 8) 0)) =
      ptsToU64 (ab 0 + 0xd0#64) .full (word64OfBytesLE (tail40.drop 16) 0) := by
    rw [htws.2.2.1]; rfl
  ipm have hsb0' consuming [hsb0] by Entails.of_eq hsb0_eq
  ipm have hsd0' consuming [H] by Entails.of_eq hsd0_eq
  dsimp only [mdpWpBlock] at h235
  ipm goal apply by h235
  ipm goal split left [hctx]; · ipm goal exact hctx
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hfut]; · ipm goal exact hfut
  ipm goal split left [hs0, hs90, hs98, hsb0', hsb8, hsd0', ud8_ba8]
  · dsimp only [MdpPpiStackErrOwn]; ipm frame
  ipm goal split left [hspe_w]
  · rw [show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega]; ipm goal exact hspe_w
  ipm goal split left [hheap']; · ipm goal exact hheap'
  ipm goal exact hret

/-! ## 3. Matched-Session `remote_identity_key` + `PublicKey::eq` (`b110..b112`, `b190..b192`) -/

set_option maxHeartbeats 600000 in
private theorem mdp_promote_matched_b110 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {wB0 wD0 v26 v21 v23 : BitVec 64}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {sd : ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a) (hpa : mallocPhysCost 70 ≤ pa) (hsa : mallocSlotsCost 70 ≤ sa) :
    let remIkRes : Except SignalProtocolError (Option IdentityKey) :=
      if sd.remoteIdentityPublic.isEmpty then .ok none
      else (decodeIdentityKey sd.remoteIdentityPublic).map some
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     MdpPpiFutErrOwn m a [] (some sd) ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     ptsToUninit (ab 0) 0x90 ∗
     ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
     ptsToUninit (ab 0 + 0x98#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToUninit (ab 0 + 0xb8#64) 0x18 ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗ Frame ∗
     (∀ₛ (paE saE : Nat),
       ⌜((∃ e, remIkRes = .error e) ∨ remIkRes = .ok none ∨
         ∃ remIk, remIkRes = .ok (some remIk) ∧ (pm.identityKey.publicKey == remIk.publicKey) = false) ∧
        pa - mallocPhysCost 70 ≤ paE ∧ sa - mallocSlotsCost 70 ≤ saE⌝ -∗
       ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
         ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
         ptsToUninit (ab 0) 3200 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         m.Heap paE saE ∗ Frame) -∗ retPost [])) ∗
     (∀ₛ (remIk : IdentityKey) (pko20 : List (BitVec 8)),
       ⌜remIkRes = .ok (some remIk) ∧ (pm.identityKey.publicKey == remIk.publicKey) = true ∧
        MdpPko20Match none none pko20⌝ -∗
       ((ctx ∗
         ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗
         MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
         ptsToUninit (a.futPtr + 0x250#64) 8 ∗
         ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
         ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
         ptsToUninit (a.futPtr + 0x298#64) 20 ∗
         ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         ptsToUninit (ab 0) 0xb0 ∗
         ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
         ptsToUninit (ab 0 + 0xb8#64) 0xbc8 ∗
         m.Heap pa sa ∗ Frame) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
          [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 0#64,
           .int .w64 resultOkNeg2Word, .int .w64 a.pollSretPtr]))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 110
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 v26, .int .w64 a.cxPtr,
       .int .w64 (ab 0 + 3216#64), .int .w64 (pl.atomAddr signedPreKeyStoreVtAtom.id),
       .int .w64 v21, .int .w64 a.signedPreKeyStorePtr, .int .w64 v23,
       .int .w64 (a.futPtr + 0x4f2#64)] := by
  dsimp only
  ipm enter as [hctx, hsret, hfut, hpm, hs0, hs90, hs98, hsb0, hsb8, hsd0, hsd8, hheap, hframe, herr_k, hok_k]
  -- Unpack MdpPpiFutErrOwn to expose h480 (a.futPtr + 0xe0) and SessionStructureOwn (a.futPtr + 0xf8)
  dsimp only [MdpPpiFutErrOwn, MdpPpiEnv, SessionRecordRawOwn, OptSessionStructureOwn] at *
  ipm have [hf0, hargs, hrec, h250, h2c0, h2c1, henv, h398, h488, h4f2, h4f3] from hyp hfut
  ipm have [u2c8, h330, u338, h388, h390, u391, h3f8, h400, h408, h410, h418, h420, u428,
            h468, h470, h478, h480] from hyp henv
  ipm have [pure hrec_bnd, hprev_vec, hss] from hyp hrec
  ipm have hss_p consuming [hss] by sessionStructure_peek_cap ((a.futPtr + 0xe0#64) + 0x18#64) sd
  ipm have ⟨pure ssCap, pure hss_cap_p, hss_cap, hss_w⟩ from hyp hss_p
  rcases hss_cap_p with ⟨hcap_ne, hrem_lt⟩
  have hcap_addr : (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 := by bv_omega
  ipm have hss_cap consuming [hss_cap] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full ssCap) hcap_addr)
  v5_ipm_do (prog_enter; prog_steps)
  have hne1 : (ssCap + 1#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; apply hcap_ne; dsimp only [vecNoneNicheWord]; bv_solve
  rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
  ipm have hss_cap consuming [hss_cap] by Entails.of_eq (congrArg (fun p => ptsToU64 p .full ssCap) hcap_addr.symm)
  ipm have hss consuming [hss_cap, hss_w] by sepImp_mp_swap _ _
  -- Enter b111 and call SessionState::remote_identity_key (sym=9, cc=11, 1:sret)
  ipm have [hud8_318, hu3f0_890] consuming [hsd8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_56, hu428_858] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 56 0x858 0x428
  v5_ipm_do (prog_enter; prog_steps)
  have h3f0_56 : (ab 0 + 0x3f0#64).toNat + 56 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 56) (by omega)
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := ab0_mod8 hab (off := 0x3f0) (by decide) (by omega)
  mdp_sret 9, 11, 1,
    E.hproto.session_state_remote_ik_ok (ab 0 + 0x3f0#64) ((a.futPtr + 0xe0#64) + 0x18#64) .full sd,
    sessionStateRemoteIkSpec, [hu3f0_56, hss] by
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, hcap_addr.symm, h3f0_al, h3f0_56, hrem_lt⟩
    · ipm frame
  ipm intro hrik_post
  ipm have [hrik_res, hss] from hyp hrik_post
  -- Case split on remIkRes
  cases hrik : (if sd.remoteIdentityPublic.isEmpty then Except.ok none
      else (decodeIdentityKey sd.remoteIdentityPublic).map some) with
  | error e =>
    dsimp only [RemoteIkResultOwn] at *
    ipm have ⟨pure pad7, pure tail32, pure ew0, pure ew1, pure he_p, htag1, hpad7, hew0, hew1, htl32⟩
      from hyp hrik_res
    rcases he_p with ⟨_, hlp7, hlt32⟩
    v5_ipm_do prog_steps
    have hew0_eq : ptsToU64 ((ab 0 + 0x3f0#64) + 8#64) .full ew0 =
        (ptsToU32 (ab 0 + 0x3f8#64) .full (ew0.truncate 32) ∗
         ptsToU32 (ab 0 + 0x3fc#64) .full ((ew0 >>> 32).truncate 32)) := by
      rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega]
      have h := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.ptsToU32_pair_u64 (ab 0 + 0x3f8#64) ew0
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; exact h
    have hew1_eq : ptsToU64 ((ab 0 + 0x3f0#64) + 16#64) .full ew1 =
        ptsToU64 (ab 0 + 0x400#64) .full ew1 := by
      rw [show (ab 0 + 0x3f0#64) + 16#64 = ab 0 + 0x400#64 by bv_omega]
    ipm have [hew0_lo, hew0_hi] consuming [hew0] by Entails.of_eq hew0_eq
    ipm have hew1' consuming [hew1] by Entails.of_eq hew1_eq
    v5_ipm_do prog_steps_block
    -- Now at b235 with copy-tag 20 error!
    let t40 := leBytes64 ew0 ++ (leBytes64 ew1 ++ (leBytes64 wD0 ++ (leBytes64 0#64 ++ leBytes64 wB0)))
    have htws := spe_copy_tail40_words ew0 ew1 wD0 0#64 wB0
    have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
    have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
    ipm have hspe_w by spe_copy20_sret_wand m.Block (a.futPtr + 0x250#64) t40 hfut250_48 htws.1
    have htag20 : (9223372036854775814#64 + 14#64 : BitVec 64) = speTagBaseWord + 20#64 := by decide
    rw [htag20]
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 235 args) :=
      fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
    ipm update u3f0 consuming [htag1] by u_reclaim1 _ _
    ipm update u3f1 consuming [hpad7] by forget_ptsTo_len ((ab 0 + 0x3f0#64) + 1#64) pad7 7 hlp7
    ipm update u3f8 consuming [hew0_lo] by u_reclaim4 _ _
    ipm update u3fc consuming [hew0_hi] by u_reclaim4 _ _
    ipm update u400 consuming [hew1'] by u_reclaim8 _ _
    ipm update u408 consuming [htl32] by forget_ptsTo_len ((ab 0 + 0x3f0#64) + 24#64) tail32 32 hlt32
    have hu3f1_a : ptsToUninit ((ab 0 + 0x3f0#64) + 1#64) 7 = ptsToUninit (ab 0 + 0x3f1#64) 7 := by
      rw [show (ab 0 + 0x3f0#64) + 1#64 = ab 0 + 0x3f1#64 by bv_omega]
    have hu408_a : ptsToUninit ((ab 0 + 0x3f0#64) + 24#64) 32 = ptsToUninit (ab 0 + 0x408#64) 32 := by
      rw [show (ab 0 + 0x3f0#64) + 24#64 = ab 0 + 0x408#64 by bv_omega]
    ipm have u3f1' consuming [u3f1] by Entails.of_eq hu3f1_a
    ipm have u408' consuming [u408] by Entails.of_eq hu408_a
    ipm have u3f0_8 consuming [u3f0, u3f1'] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 1 7 0x3f1 8)
    ipm have u3f8_8 consuming [u3f8, u3fc] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f8 4 4 0x3fc 8)
    ipm have u3f0_16 consuming [u3f0_8, u3f8_8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
    ipm have u3f0_24 consuming [u3f0_16, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 8 0x400 24)
    ipm have u3f0_56 consuming [u3f0_24, u408'] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 24 32 0x408 56)
    ipm have ud8_428 consuming [hud8_318, u3f0_56] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 56 0x3f0 0x350)
    ipm have ud8_ba8 consuming [ud8_428, hu428_858] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x350 0x858 0x428 0xba8)
    have hsb0_eq : ptsToU64 (ab 0 + 0xb0#64) .full wB0 =
        ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (t40.drop 32) 0) := by rw [htws.2.2.2.2.2]
    have hsd0_eq : ptsToU64 (ab 0 + 0xd0#64) .full wD0 =
        ptsToU64 (ab 0 + 0xd0#64) .full (word64OfBytesLE (t40.drop 16) 0) := by rw [htws.2.2.2.1]
    ipm have hsb0' consuming [hsb0] by Entails.of_eq hsb0_eq
    ipm have hsd0' consuming [hsd0] by Entails.of_eq hsd0_eq
    have h235 := mdp_ppi_err_from_b235 E ab retPost tailPost a [] (some sd) pa sa
      (speTagBaseWord + 20#64) 0#64 a.cxPtr (ab 0 + 3216#64) (ew1 >>> 32) 0#64
      (((ew0 >>> 32).truncate 32).zeroExtend 64) ((ew0.truncate 32).zeroExtend 64) ew1
      (tail40 := t40) ha (by decide) (by decide) htws.1
      (by rw [htws.2.1]; bv_solve) (by rw [htws.2.1]; bv_solve)
      (by rw [htws.2.2.1]) (by rw [htws.2.2.1])
      (by rw [htws.2.2.2.2.1]) (by rw [htws.2.2.2.2.1]; decide)
    dsimp only [mdpWpBlock] at h235
    ipm goal apply by h235
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hf0, hargs, hprev_vec, hss, h250, h2c0, h2c1, u2c8, h330, u338, h388, h390, u391,
                         h3f8, h400, h408, h410, h418, h420, u428, h468, h470, h478, h480, h398, h488, h4f2, h4f3]
    · ipm have hrec consuming [hprev_vec, hss] by
        (show _ ⊢ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) from
          AtomSep.pure_sepConj_intro_left hrec_bnd Entails.rfl)
      dsimp only [MdpPpiFutErrOwn, MdpPpiEnv]
      ipm frame
    ipm goal split left [hs0, hs90, hs98, hsb0', hsb8, hsd0', ud8_ba8]
    · dsimp only [MdpPpiStackErrOwn]; ipm frame
    ipm goal split left [hspe_w]
    · rw [show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega]; ipm goal exact hspe_w
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm intro hex
    ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ pa
    ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ sa
    ipm goal apply hyp herr2
    ipm goal split left []
    · ipm goal pure; exact ⟨Or.inl ⟨e, rfl⟩, by omega, by omega⟩
    · ipm frame
  | ok optIk =>
    cases optIk with
    | none =>
      dsimp only [RemoteIkResultOwn] at *
      ipm have ⟨pure pad54, pure hp54, htag0, htag0b, hpad54⟩ from hyp hrik_res
      rcases hp54 with ⟨_, hlp54⟩
      v5_ipm_do prog_steps
      have h3f1_addr : (ab 0 + 0x3f0#64) + 1#64 = ab 0 + 0x3f1#64 := by bv_omega
      ipm have htag0b consuming [htag0b] by Entails.of_eq (congrArg (fun p => ptsToU8 p .full 0#8) h3f1_addr)
      -- Split pad54 into 32B (read by b190) + 22B, and split hu428_858 for 0x930/0x934/0xaa0/0xaa8
      let bs32 := pad54.take 32
      let bs22 := pad54.drop 32
      have h32 : bs32.length = 32 := by simp [bs32, hlp54]
      have h22 : bs22.length = 22 := by simp [bs22, hlp54]
      have h54_sp : ptsTo ((ab 0 + 0x3f0#64) + 2#64) .full pad54 =
          (ptsToU32 (ab 0 + 0x3f2#64) .full (word32OfBytesLE bs32 0) ∗
           ptsToU16 (ab 0 + 0x3f6#64) .full (word16OfBytesLE (bs32.drop 4) 0) ∗
           ptsToU64 (ab 0 + 0x3f8#64) .full (word64OfBytesLE (bs32.drop 6) 0) ∗
           ptsToU64 (ab 0 + 0x400#64) .full (word64OfBytesLE (bs32.drop 14) 0) ∗
           ptsToU64 (ab 0 + 0x408#64) .full (word64OfBytesLE (bs32.drop 22) 0) ∗
           ptsToU16 (ab 0 + 0x410#64) .full (word16OfBytesLE (bs32.drop 30) 0) ∗
           ptsTo (ab 0 + 0x412#64) .full bs22) := by
        rw [show (ab 0 + 0x3f0#64) + 2#64 = ab 0 + 0x3f2#64 by bv_omega,
            show pad54 = bs32 ++ bs22 from (List.take_append_drop 32 pad54).symm,
            ptsTo_append (by simp [h32, h22]), h32,
            show (ab 0 + 0x3f2#64) + BitVec.ofNat 64 32 = ab 0 + 0x412#64 by bv_omega,
            split_ptsTo_32_4_2_8_8_8_2 (ab 0 + 0x3f2#64) h32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
      ipm have [h3f2_w, h3f6_h, h3f8_q, h400_q, h408_q, h410_h, h412_22] consuming [hpad54] by
        Entails.of_eq h54_sp
      ipm have [hu428_508, hu930_350] consuming [hu428_858] by u_split_ab (ab 0) 0x428 0x508 0x350 0x930
      ipm have [hu930_04, hu934_34c] consuming [hu930_350] by u_split_ab (ab 0) 0x930 4 0x34c 0x934
      ipm have [hu934_02, hu936_34a] consuming [hu934_34c] by u_split_ab (ab 0) 0x934 2 0x34a 0x936
      ipm have [hu936_16a, huaa0_1e0] consuming [hu936_34a] by u_split_ab (ab 0) 0x936 0x16a 0x1e0 0xaa0
      ipm have [huaa0_08, huaa8_1d8] consuming [huaa0_1e0] by u_split_ab (ab 0) 0xaa0 8 0x1d8 0xaa8
      ipm have [huaa8_02, huaaa_1d6] consuming [huaa8_1d8] by u_split_ab (ab 0) 0xaa8 2 0x1d6 0xaaa
      v5_ipm_do prog_steps_block
      -- Now at b197! Reclaim 0x3f0..0x428 and 0x930/0x934/0xaa0/0xaa8 and apply mdp_err_str_b197!
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 197 args) :=
        fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
      dsimp only [Val.encodeLE, Val.asInt] at *
      ipm update u3f0 consuming [htag0] by u_reclaim1 _ _
      ipm update u3f1' consuming [htag0b] by u_reclaim1 _ _
      ipm update u3f2 consuming [h3f2_w] by u_reclaim4 _ _
      ipm update u3f6 consuming [h3f6_h] by u_reclaim2 _ _
      ipm update u3f8 consuming [h3f8_q] by u_reclaim8 _ _
      ipm update u400 consuming [h400_q] by u_reclaim8 _ _
      ipm update u408 consuming [h408_q] by u_reclaim8 _ _
      ipm update u410 consuming [h410_h] by u_reclaim2 _ _
      ipm update u412 consuming [h412_22] by forget_ptsTo_len (ab 0 + 0x412#64) bs22 22 h22
      ipm update uaa8 consuming [H] by u_reclaim2 _ _
      ipm update uaa0 consuming [H1] by u_reclaim8 _ _
      ipm update u934 consuming [H11] by u_reclaim2 _ _
      ipm update u930 consuming [H111] by u_reclaim4 _ _
      ipm have um1 consuming [u3f0, u3f1'] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 1 1 0x3f1 2)
      ipm have um2 consuming [um1, u3f2] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 2 4 0x3f2 6)
      ipm have um3 consuming [um2, u3f6] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 6 2 0x3f6 8)
      ipm have um4 consuming [um3, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
      ipm have um5 consuming [um4, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 8 0x400 24)
      ipm have um6 consuming [um5, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 24 8 0x408 32)
      ipm have um7 consuming [um6, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 32 2 0x410 34)
      ipm have um8 consuming [um7, u412] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 34 22 0x412 56)
      ipm have um9 consuming [hud8_318, um8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 56 0x3f0 0x350)
      ipm have um10 consuming [um9, hu428_508] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x350 0x508 0x428 0x858)
      ipm have um11 consuming [um10, u930] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x858 4 0x930 0x85c)
      ipm have um12 consuming [um11, u934] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x85c 2 0x934 0x85e)
      ipm have um13 consuming [um12, hu936_16a] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x85e 0x16a 0x936 0x9c8)
      ipm have um14 consuming [um13, uaa0] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9c8 8 0xaa0 0x9d0)
      ipm have um15 consuming [um14, uaa8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9d0 2 0xaa8 0x9d2)
      ipm have ud8_ba8 consuming [um15, huaaa_1d6] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9d2 0x1d6 0xaaa 0xba8)
      have h197 := mdp_err_str_b197 E hab retPost tailPost a (pa := pa) (sa := sa) (wB0 := wB0) (wD0 := wD0)
        (prev := []) (curr := some sd) ha hpa hsa
      dsimp only [mdpWpBlock] at h197
      ipm goal apply by h197
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hf0, hargs, hprev_vec, hss, h250, h2c0, h2c1, u2c8, h330, u338, h388, h390, u391,
                           h3f8, h400, h408, h410, h418, h420, u428, h468, h470, h478, h480, h398, h488, h4f2, h4f3]
      · ipm have hrec consuming [hprev_vec, hss] by
          (show _ ⊢ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) from
            AtomSep.pure_sepConj_intro_left hrec_bnd Entails.rfl)
        dsimp only [MdpPpiFutErrOwn, MdpPpiEnv]
        ipm frame
      ipm goal split left [hs0]; · ipm goal exact hs0
      ipm goal split left [hs90]; · ipm goal exact hs90
      ipm goal split left [hs98]; · ipm goal exact hs98
      ipm goal split left [hsb0]; · ipm goal exact hsb0
      ipm goal split left [hsb8]; · ipm goal exact hsb8
      ipm goal split left [hsd0]; · ipm goal exact hsd0
      ipm goal split left [ud8_ba8]; · ipm goal exact ud8_ba8
      ipm goal split left [hheap]; · ipm goal exact hheap
      ipm intro hex
      ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ (pa - mallocPhysCost 70)
      ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ (sa - mallocSlotsCost 70)
      ipm goal apply hyp herr2
      ipm goal split left []
      · ipm goal pure; exact ⟨Or.inr (Or.inl rfl), Nat.le_refl _, Nat.le_refl _⟩
      · ipm frame
    | some remIk =>
      dsimp only [RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt] at *
      ipm have ⟨pure pad22, pure hp22, htag0, htag1, hrik_ik, hpad22⟩ from hyp hrik_res
      rcases hp22 with ⟨_, hlp22⟩
      ipm have [pure _hrik_bnd, hrik_bs] from hyp hrik_ik
      v5_ipm_do prog_steps
      have h3f1_addr : (ab 0 + 0x3f0#64) + 1#64 = ab 0 + 0x3f1#64 := by bv_omega
      ipm have htag1 consuming [htag1] by Entails.of_eq (congrArg (fun p => ptsToU8 p .full 1#8) h3f1_addr)
      have hrik_len : remIk.publicKey.bytes.toList.length = 32 := by simp
      have hrik_sp : ptsTo ((ab 0 + 0x3f0#64) + 2#64) .full remIk.publicKey.bytes.toList =
          (ptsToU32 (ab 0 + 0x3f2#64) .full (word32OfBytesLE remIk.publicKey.bytes.toList 0) ∗
           ptsToU16 (ab 0 + 0x3f6#64) .full (word16OfBytesLE (remIk.publicKey.bytes.toList.drop 4) 0) ∗
           ptsToU64 (ab 0 + 0x3f8#64) .full (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 6) 0) ∗
           ptsToU64 (ab 0 + 0x400#64) .full (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 14) 0) ∗
           ptsToU64 (ab 0 + 0x408#64) .full (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 22) 0) ∗
           ptsToU16 (ab 0 + 0x410#64) .full (word16OfBytesLE (remIk.publicKey.bytes.toList.drop 30) 0)) := by
        rw [show (ab 0 + 0x3f0#64) + 2#64 = ab 0 + 0x3f2#64 by bv_omega,
            split_ptsTo_32_4_2_8_8_8_2 (ab 0 + 0x3f2#64) hrik_len]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ipm have [h3f2_w, h3f6_h, h3f8_q, h400_q, h408_q, h410_h] consuming [hrik_bs] by
        Entails.of_eq hrik_sp
      ipm have [hu428_508, hu930_350] consuming [hu428_858] by u_split_ab (ab 0) 0x428 0x508 0x350 0x930
      ipm have [hu930_04, hu934_34c] consuming [hu930_350] by u_split_ab (ab 0) 0x930 4 0x34c 0x934
      ipm have [hu934_02, hu936_34a] consuming [hu934_34c] by u_split_ab (ab 0) 0x934 2 0x34a 0x936
      ipm have [hu936_16a, huaa0_1e0] consuming [hu936_34a] by u_split_ab (ab 0) 0x936 0x16a 0x1e0 0xaa0
      ipm have [huaa0_08, huaa8_1d8] consuming [huaa0_1e0] by u_split_ab (ab 0) 0xaa0 8 0x1d8 0xaa8
      ipm have [huaa8_02, huaaa_1d6] consuming [huaa8_1d8] by u_split_ab (ab 0) 0xaa8 2 0x1d6 0xaaa
      v5_ipm_do prog_steps_block
      -- Now at b191! Reclaim ab 0 + 0x3f0..0x410 into 4+2+8+8+8+2 uninit slots for b191's 6 stores!
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 191 args) :=
        fun _ => mdp_wpBlock_elimBupd_of_pures_load [(.allocaAddr 0 2352, [])] .w32 0 _ (by rfl) (by rfl)
      dsimp only [Val.encodeLE, Val.asInt] at *
      ipm have hs_aa8 consuming [H] by Entails.rfl
      ipm have hs_aa0 consuming [H1] by Entails.rfl
      ipm have hs_934 consuming [H11] by Entails.rfl
      ipm have hs_930 consuming [H111] by Entails.rfl
      ipm update u3f0 consuming [htag0] by u_reclaim1 _ _
      ipm update u3f1' consuming [htag1] by u_reclaim1 _ _
      ipm update u3f2 consuming [h3f2_w] by u_reclaim4 _ _
      ipm update u3f6 consuming [h3f6_h] by u_reclaim2 _ _
      ipm update u3f8 consuming [h3f8_q] by u_reclaim8 _ _
      ipm update u400 consuming [h400_q] by u_reclaim8 _ _
      ipm update u408 consuming [h408_q] by u_reclaim8 _ _
      ipm update u410 consuming [h410_h] by u_reclaim2 _ _
      ipm update u412 consuming [hpad22] by forget_ptsTo_len ((ab 0 + 0x3f0#64) + 0x22#64) pad22 22 hlp22
      have hu412_a : ptsToUninit ((ab 0 + 0x3f0#64) + 0x22#64) 22 = ptsToUninit (ab 0 + 0x412#64) 22 := by
        rw [show (ab 0 + 0x3f0#64) + 0x22#64 = ab 0 + 0x412#64 by bv_omega]
      ipm have u412' consuming [u412] by Entails.of_eq hu412_a
      ipm have um1 consuming [u3f0, u3f1'] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 1 1 0x3f1 2)
      ipm have um2 consuming [um1, u3f2] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 2 4 0x3f2 6)
      ipm have um3 consuming [um2, u3f6] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 6 2 0x3f6 8)
      ipm have um4 consuming [um3, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
      ipm have um5 consuming [um4, u400] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 16 8 0x400 24)
      ipm have um6 consuming [um5, u408] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 24 8 0x408 32)
      ipm have um7 consuming [um6, u410] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 32 2 0x410 34)
      ipm have um8 consuming [um7, u412'] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 34 22 0x412 56)
      ipm have [u3f0_04, u3f4_52] consuming [um8] by u_split_ab (ab 0) 0x3f0 4 52 0x3f4
      ipm have [u3f4_02, u3f6_50] consuming [u3f4_52] by u_split_ab (ab 0) 0x3f4 2 50 0x3f6
      ipm have [u3f6_08, u3fe_42] consuming [u3f6_50] by u_split_ab (ab 0) 0x3f6 8 42 0x3fe
      ipm have [u3fe_08, u406_34] consuming [u3fe_42] by u_split_ab (ab 0) 0x3fe 8 34 0x406
      ipm have [u406_08, u40e_26] consuming [u406_34] by u_split_ab (ab 0) 0x406 8 26 0x40e
      ipm have [u40e_02, u410_24] consuming [u40e_26] by u_split_ab (ab 0) 0x40e 2 24 0x410
      -- Step b191 up to PublicKey::eq (sym=27, cc=14, 2 -> 1)
      v5_ipm_do (prog_enter; prog_steps)
      dsimp only [Val.encodeLE, Val.asInt, Val.as64] at *
      simp only [↓reduceDIte]
      have hpk_re_eq :
          (ptsTo (ab 0 + 0x3f0#64) .full (leBytes32 (word32OfBytesLE remIk.publicKey.bytes.toList 0)) ∗
           ptsTo (ab 0 + 0x3f4#64) .full (leBytes16 (word16OfBytesLE (remIk.publicKey.bytes.toList.drop 4) 0)) ∗
           ptsTo (ab 0 + 0x3f6#64) .full (leBytes64 (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 6) 0)) ∗
           ptsTo (ab 0 + 0x3fe#64) .full (leBytes64 (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 14) 0)) ∗
           ptsTo (ab 0 + 0x406#64) .full (leBytes64 (word64OfBytesLE (remIk.publicKey.bytes.toList.drop 22) 0)) ∗
           ptsTo (ab 0 + 0x40e#64) .full (leBytes16 (word16OfBytesLE (remIk.publicKey.bytes.toList.drop 30) 0))) =
          ptsTo (ab 0 + 0x3f0#64) .full remIk.publicKey.bytes.toList := by
        have h := (split_ptsTo_32_4_2_8_8_8_2 (ab 0 + 0x3f0#64) hrik_len).symm
        dsimp only [ptsToU32, ptsToU16, ptsToU64] at h
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
        rw [← h]
      ipm have hpk_b consuming [H1111, H11, H11111, H111, H1, H] by Entails.of_eq hpk_re_eq
      have h3f0_32 : (ab 0 + 0x3f0#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 32) (by omega)
      ipm have [hpm_ik, hpm_ik_w] consuming [hpm] by pksm_borrow_ik a.ctPtr dqCt pm innerAddrs
      mdp_exec 27, 14, 2, 1,
        E.hproto.public_key_eq_ok (a.ctPtr + 0xc8#64) (ab 0 + 0x3f0#64) dqCt .full
          pm.identityKey.publicKey remIk.publicKey,
        publicKeyEqSpec, [hpm_ik, hpk_b] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl⟩
        ipm goal split left [hpm_ik]; · ipm goal exact hpm_ik
        dsimp only [PublicKeyAt]
        ipm goal split left []; · ipm goal pure; exact h3f0_32
        ipm goal exact hpk_b
      ipm intro pure eqR; ipm intro heq_post
      ipm have [pure heq_val, hpm_ik, hpk_b'] from hyp heq_post
      ipm have hpm consuming [hpm_ik, hpm_ik_w] by sepImp_mp_swap _ _
      -- Step remaining ops after PublicKey::eq to condBr!
      v5_ipm_do prog_steps_block
      dsimp only [PublicKeyAt] at *
      ipm have [pure _, hpk_bs'] from hyp hpk_b'
      cases heq : (pm.identityKey.publicKey == remIk.publicKey) with
      | false =>
        rw [heq] at heq_val; subst heq_val
        simp only [Bool.false_eq_true, ↓reduceIte, show (0#64 &&& 1#64 == 0#64) = true by decide]
        have : ∀ args, AtomSep.IPM.ElimBupd
            (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
              { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
              { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 197 args) :=
          fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
        ipm update u3f0_32 consuming [hpk_bs'] by forget_ptsTo_len (ab 0 + 0x3f0#64) _ 32 hrik_len
        ipm update u930 consuming [H1111112] by u_reclaim4 _ _
        ipm update u934 consuming [H1111113] by u_reclaim2 _ _
        ipm update uaa0 consuming [hs_aa0] by u_reclaim8 _ _
        ipm update uaa8 consuming [H1111115] by u_reclaim2 _ _
        ipm have u3f0_56 consuming [u3f0_32, u410_24] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 32 24 0x410 56)
        ipm have um1 consuming [hud8_318, u3f0_56] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 56 0x3f0 0x350)
        ipm have um2 consuming [um1, hu428_508] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x350 0x508 0x428 0x858)
        ipm have um3 consuming [um2, u930] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x858 4 0x930 0x85c)
        ipm have um4 consuming [um3, u934] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x85c 2 0x934 0x85e)
        ipm have um5 consuming [um4, hu936_16a] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x85e 0x16a 0x936 0x9c8)
        ipm have um6 consuming [um5, uaa0] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9c8 8 0xaa0 0x9d0)
        ipm have um7 consuming [um6, uaa8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9d0 2 0xaa8 0x9d2)
        ipm have ud8_ba8 consuming [um7, huaaa_1d6] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9d2 0x1d6 0xaaa 0xba8)
        have h197 := mdp_err_str_b197 E hab retPost tailPost a (pa := pa) (sa := sa) (wB0 := wB0) (wD0 := wD0)
          (prev := []) (curr := some sd) ha hpa hsa
        dsimp only [mdpWpBlock] at h197
        ipm goal apply by h197
        ipm goal split left [hctx]; · ipm goal exact hctx
        ipm goal split left [hsret]; · ipm goal exact hsret
        ipm goal split left [hf0, hargs, hprev_vec, hss, h250, h2c0, h2c1, u2c8, h330, u338, h388, h390, u391,
                             h3f8, h400, h408, h410, h418, h420, u428, h468, h470, h478, h480, h398, h488, h4f2, h4f3]
        · ipm have hrec consuming [hprev_vec, hss] by
            (show _ ⊢ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) from
              AtomSep.pure_sepConj_intro_left hrec_bnd Entails.rfl)
          dsimp only [MdpPpiFutErrOwn, MdpPpiEnv]
          ipm frame
        ipm goal split left [hs0]; · ipm goal exact hs0
        ipm goal split left [hs90]; · ipm goal exact hs90
        ipm goal split left [hs98]; · ipm goal exact hs98
        ipm goal split left [hsb0]; · ipm goal exact hsb0
        ipm goal split left [hsb8]; · ipm goal exact hsb8
        ipm goal split left [hsd0]; · ipm goal exact hsd0
        ipm goal split left [ud8_ba8]; · ipm goal exact ud8_ba8
        ipm goal split left [hheap]; · ipm goal exact hheap
        ipm intro hex
        ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ (pa - mallocPhysCost 70)
        ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ (sa - mallocSlotsCost 70)
        ipm goal apply hyp herr2
        ipm goal split left []
        · ipm goal pure; exact ⟨Or.inr (Or.inr ⟨remIk, rfl, heq⟩), Nat.le_refl _, Nat.le_refl _⟩
        · ipm frame
      | true =>
        rw [heq] at heq_val; subst heq_val
        simp only [↓reduceIte, show (1#64 &&& 1#64 == 0#64) = false by decide, Bool.false_eq_true]
        -- Step b192 -> b235 (Ok!) -> mdp_ppi_ok_from_b235 -> b243!
        v5_ipm_do (prog_enter; prog_steps_block)
        have : ∀ args, AtomSep.IPM.ElimBupd
            (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
              { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
              { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 235 args) :=
          fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
        ipm update u3f0_32 consuming [hpk_bs'] by forget_ptsTo_len (ab 0 + 0x3f0#64) _ 32 hrik_len
        ipm update u930 consuming [H1111112] by u_reclaim4 _ _
        ipm update u934 consuming [H1111113] by u_reclaim2 _ _
        ipm update uaa0 consuming [hs_aa0] by u_reclaim8 _ _
        ipm update uaa8 consuming [H1111115] by u_reclaim2 _ _
        ipm have u3f0_56 consuming [u3f0_32, u410_24] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 32 24 0x410 56)
        ipm have um1 consuming [hud8_318, u3f0_56] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 56 0x3f0 0x350)
        ipm have um2 consuming [um1, hu428_508] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x350 0x508 0x428 0x858)
        ipm have um3 consuming [um2, u930] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x858 4 0x930 0x85c)
        ipm have um4 consuming [um3, u934] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x85c 2 0x934 0x85e)
        ipm have um5 consuming [um4, hu936_16a] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x85e 0x16a 0x936 0x9c8)
        ipm have um6 consuming [um5, uaa0] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9c8 8 0xaa0 0x9d0)
        ipm have um7 consuming [um6, uaa8] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9d0 2 0xaa8 0x9d2)
        ipm have ud8_ba8 consuming [um7, huaaa_1d6] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x9d2 0x1d6 0xaaa 0xba8)
        let pko20 := leBytes32 2#32 ++ (leBytes32 (a.signedPreKeyStorePtr.truncate 32) ++
          (leBytes32 0#32 ++ (leBytes32 ((pl.atomAddr signedPreKeyStoreVtAtom.id).truncate 32) ++
            leBytes32 (wD0.truncate 32))))
        have hpko_w := pko20_words 2#32 (a.signedPreKeyStorePtr.truncate 32) 0#32
          ((pl.atomAddr signedPreKeyStoreVtAtom.id).truncate 32) (wD0.truncate 32)
        have hpko_match : MdpPko20Match none none pko20 := ⟨hpko_w.1, hpko_w.2.1⟩
        have hpair0 := pair32_word64_bytes 2#32 (a.signedPreKeyStorePtr.truncate 32)
        have hpair1 := pair32_word64_bytes 0#32 ((pl.atomAddr signedPreKeyStoreVtAtom.id).truncate 32)
        have h258_eq : word64OfBytesLE pko20 0 =
            (2#32 : BitVec 32).zeroExtend 64 ||| ((a.signedPreKeyStorePtr.truncate 32).zeroExtend 64 <<< 32) := by
          dsimp only [pko20]; rw [← List.append_assoc, ← hpair0.2.2]; exact word64_append_left _ _
        have h260_eq : word64OfBytesLE (pko20.drop 8) 0 =
            (0#32 : BitVec 32).zeroExtend 64 ||| (((pl.atomAddr signedPreKeyStoreVtAtom.id).truncate 32).zeroExtend 64 <<< 32) := by
          dsimp only [pko20]
          have hd8 : (leBytes32 2#32 ++ (leBytes32 (a.signedPreKeyStorePtr.truncate 32) ++
              (leBytes32 0#32 ++ (leBytes32 ((pl.atomAddr signedPreKeyStoreVtAtom.id).truncate 32) ++
                leBytes32 (wD0.truncate 32))))).drop 8 =
              leBytes32 0#32 ++ (leBytes32 ((pl.atomAddr signedPreKeyStoreVtAtom.id).truncate 32) ++
                leBytes32 (wD0.truncate 32)) := by
            rw [← List.append_assoc, ← hpair0.2.2]; exact @List.drop_left _ (leBytes64 _) _
          rw [hd8, ← List.append_assoc, ← hpair1.2.2]; exact word64_append_left _ _
        have hok235 := mdp_ppi_ok_from_b235 E ab retPost tailPost a [] (some sd)
          0#64 (pl.atomAddr signedPreKeyStoreVtAtom.id) 0#64 a.signedPreKeyStorePtr 2#64 0#64 wB0 wD0 (pko20 := pko20)
          hpko_w.1 (by rw [h258_eq, hpair0.1]; decide) (by rw [h258_eq, hpair0.2.1])
          (by rw [h260_eq, hpair1.1]; decide) (by rw [h260_eq, hpair1.2.1])
          (by rw [hpko_w.2.2.2.2.2])
        dsimp only [mdpWpBlock] at hok235
        ipm goal apply by hok235
        ipm goal split left [hf0, hargs, hprev_vec, hss, h250, h2c0, h2c1, u2c8, h330, u338, h388, h390, u391,
                             h3f8, h400, h408, h410, h418, h420, u428, h468, h470, h478, h480, h398, h488, h4f2, h4f3]
        · ipm have hrec consuming [hprev_vec, hss] by
            (show _ ⊢ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) from
              AtomSep.pure_sepConj_intro_left hrec_bnd Entails.rfl)
          dsimp only [MdpPpiFutErrOwn, MdpPpiEnv]
          ipm frame
        ipm goal split left [hs0]; · ipm goal exact hs0
        ipm goal split left [hs90]; · ipm goal exact hs90
        ipm goal split left [hs98]; · ipm goal exact hs98
        ipm goal split left [hsb0]; · ipm goal exact hsb0
        ipm goal split left [hsb8]; · ipm goal exact hsb8
        ipm goal split left [hsd0]; · ipm goal exact hsd0
        ipm goal split left [ud8_ba8]; · ipm goal exact ud8_ba8
        ipm intro h243_in
        ipm have h1 consuming [hok_k] by AtomSep.sepForall_elim _ remIk
        ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ pko20
        ipm goal apply hyp h2
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, heq, hpko_match⟩
        dsimp only [SessionRecordRawOwn, OptSessionStructureOwn] at *
        ipm frame

/-! ## 4. Main `promote_matching_session` Theorem (`b103`) -/

set_option maxHeartbeats 800000 in
/-- Verifies `b103` (`+0x0800`): `PublicKey::serialize`, `SessionRecord::promote_matching_session`,
error / v3-rejection / matched-session `remote_identity_key` + `PublicKey::eq` paths, and handoff
to `b173` (prekey loads) when `matched = false ∧ pm.messageVersion ≠ 3#8`. -/
theorem mdp_front_promote_matching_b103 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : MdpHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    [∀ vs, AtomSep.IPM.ElimBupd (retPost vs)]
    (a : MdpArgs) {pa sa : Nat} {wB0 wD0 : BitVec 64}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {curr : Option ProtoSessionData} {Frame : SepProp}
    (ha : MdpArgsValid a)
    (hpa : 2200000 + pops.callPhys ≤ pa) (hsa : 128 + pops.callSlots ≤ sa)
    (hpm_bnd : pops.promoteMatchingBounded [] curr)
    (hdom_pm : ∀ matched prev' curr',
      pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize =
        some (matched, prev', curr') →
      prev' = [] ∧ (matched = true → ∃ sd, curr' = some sd)) :
    (ctx ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit a.futPtr 0x70 ∗
     MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
     SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr ∗
     ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
     ptsToUninit (a.futPtr + 0x2c8#64) 0x68 ∗
     ptsToU64 (a.futPtr + 0x330#64) .full a.remoteAddrPtr ∗
     ptsToUninit (a.futPtr + 0x338#64) 0x50 ∗
     ptsToU64 (a.futPtr + 0x388#64) .full (a.ctPtr + 200#64) ∗
     ptsToU8 (a.futPtr + 0x390#64) .full 0#8 ∗
     ptsToUninit (a.futPtr + 0x391#64) 0x161 ∗
     ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
     ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
     PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
     ptsToUninit (ab 0) 0xa8 ∗
     ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
     ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
     ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
     ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
     ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
     ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
     ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
     m.Heap pa sa ∗ Frame ∗
     (∀ₛ (paE saE : Nat),
       ⌜(pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = none ∨
         (∃ curr', pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize =
            some (false, [], curr') ∧ pm.messageVersion = 3#8) ∨
         (∃ sd, pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize =
            some (true, [], some sd) ∧
            (let remIkRes : Except SignalProtocolError (Option IdentityKey) :=
               if sd.remoteIdentityPublic.isEmpty then .ok none
               else (decodeIdentityKey sd.remoteIdentityPublic).map some
             (∃ e, remIkRes = .error e) ∨ remIkRes = .ok none ∨
             ∃ remIk, remIkRes = .ok (some remIk) ∧
               (pm.identityKey.publicKey == remIk.publicKey) = false))) ∧
        pa - (2200000 + pops.callPhys) ≤ paE ∧ sa - (128 + pops.callSlots) ≤ saE⌝ -∗
       ((PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
         ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
         ptsToUninit (ab 0) 3200 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         m.Heap paE saE ∗ Frame) -∗ retPost [])) ∗
     (∀ₛ (sd : ProtoSessionData) (remIk : IdentityKey) (pko20 : List (BitVec 8)) (paM saM : Nat),
       ⌜pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (true, [], some sd) ∧
        (if sd.remoteIdentityPublic.isEmpty then .ok none
         else (decodeIdentityKey sd.remoteIdentityPublic).map some) = .ok (some remIk) ∧
        (pm.identityKey.publicKey == remIk.publicKey) = true ∧
        MdpPko20Match none none pko20 ∧
        pa - (2200000 + pops.callPhys) ≤ paM ∧ sa - (128 + pops.callSlots) ≤ saM⌝ -∗
       ((ctx ∗
         ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗
         MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
         ptsToUninit (a.futPtr + 0x250#64) 8 ∗
         ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
         ptsToUninit (a.futPtr + 0x26c#64) 0x2c ∗
         ptsToUninit (a.futPtr + 0x298#64) 20 ∗
         ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
         ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
         ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         ptsToUninit (ab 0) 0xb0 ∗
         ptsToU64 (ab 0 + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
         ptsToUninit (ab 0 + 0xb8#64) 0xbc8 ∗
         m.Heap paM saM ∗ Frame) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 243
          [.int .w64 a.futPtr, .int .w64 (ab 0 + 0x380#64), .int .w64 a.remoteAddrPtr,
           .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64), .int .w64 0#64,
           .int .w64 resultOkNeg2Word, .int .w64 a.pollSretPtr])) ∗
     (∀ₛ (curr' : Option ProtoSessionData) (paU saU : Nat),
       ⌜pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr') ∧
        pm.messageVersion ≠ 3#8 ∧
        pa - (2200000 + pops.callPhys) ≤ paU ∧ sa - (128 + pops.callSlots) ≤ saU⌝ -∗
       ((ctx ∗
         ptsToUninit a.pollSretPtr 48 ∗
         MdpPpiFutErrOwn m a [] curr' ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         ptsToUninit (ab 0) 0x90 ∗
         ptsToU64 (ab 0 + 0x90#64) .full (a.futPtr + 0x398#64) ∗
         ptsToUninit (ab 0 + 0x98#64) 0x10 ∗
         ptsToU64 (ab 0 + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
         ptsToU64 (ab 0 + 0xb0#64) .full wB0 ∗
         ptsToU64 (ab 0 + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (ab 0 + 0xc0#64) .full a.cxPtr ∗
         ptsToU64 (ab 0 + 0xc8#64) .full a.pollSretPtr ∗
         ptsToU64 (ab 0 + 0xd0#64) .full wD0 ∗
         ptsToUninit (ab 0 + 0xd8#64) 0xba8 ∗
         m.Heap paU saU ∗ Frame) -∗
        mdpWpBlock pl ctx m pops sops ab retPost tailPost 173
          [.int .w64 a.ctPtr, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
           .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
           .int .w64 (pl.atomAddr signedPreKeyStoreVtAtom.id),
           .int .w64 a.signedPreKeyStorePtr]))) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 103
      [.int .w64 a.kyberPreKeyStorePtr, .int .w64 a.futPtr, .int .w64 a.pollSretPtr,
       .int .w64 (a.futPtr + 0x398#64), .int .w64 a.cxPtr, .int .w64 (ab 0 + 3216#64),
       .int .w64 (pl.atomAddr signedPreKeyStoreVtAtom.id),
       .int .w64 a.signedPreKeyStorePtr, .int .w64 (a.futPtr + 0xe0#64),
       .int .w64 a.ctPtr, .int .w64 (pl.atomAddr kyberPreKeyStoreVtAtom.id),
       .int .w64 a.preKeyStorePtr, .int .w64 a.remoteAddrPtr,
       .int .w64 (pl.atomAddr preKeyStoreVtAtom.id), .int .w64 a.localAddrPtr,
       .int .w64 a.identityStorePtr, .int .w64 (pl.atomAddr identityStoreVtAtom.id)] := by
  ipm enter as [hctx, hsret, hf0, hargs, hrec, h250, h2c0, h2c1, u2c8, h330, u338, h388, h390,
                u391_161, h4f2_0, h4f3, hpm, hu00_a8, ha8_v, hb0_v, hb8_v, hc0_v, hc8_v, hd0_v,
                hud8_ba8, hheap, hframe, herr_k, hok_k, hunm_k]
  -- Split u391_161 for b103's 10 u64 stores (MdpPpiEnv) + 1 u8 store at 0x4f1
  ipm have [u391_07, u398_15a] consuming [u391_161] by u_split_ab a.futPtr 0x391 7 0x15a 0x398
  ipm have [u398_60, u3f8_fa] consuming [u398_15a] by u_split_ab a.futPtr 0x398 0x60 0xfa 0x3f8
  ipm have [u3f8_08, u400_f2] consuming [u3f8_fa] by u_split_ab a.futPtr 0x3f8 8 0xf2 0x400
  ipm have [u400_08, u408_ea] consuming [u400_f2] by u_split_ab a.futPtr 0x400 8 0xea 0x408
  ipm have [u408_08, u410_e2] consuming [u408_ea] by u_split_ab a.futPtr 0x408 8 0xe2 0x410
  ipm have [u410_08, u418_da] consuming [u410_e2] by u_split_ab a.futPtr 0x410 8 0xda 0x418
  ipm have [u418_08, u420_d2] consuming [u418_da] by u_split_ab a.futPtr 0x418 8 0xd2 0x420
  ipm have [u420_08, u428_ca] consuming [u420_d2] by u_split_ab a.futPtr 0x420 8 0xca 0x428
  ipm have [u428_40, u468_8a] consuming [u428_ca] by u_split_ab a.futPtr 0x428 0x40 0x8a 0x468
  ipm have [u468_08, u470_82] consuming [u468_8a] by u_split_ab a.futPtr 0x468 8 0x82 0x470
  ipm have [u470_08, u478_7a] consuming [u470_82] by u_split_ab a.futPtr 0x470 8 0x7a 0x478
  ipm have [u478_08, u480_72] consuming [u478_7a] by u_split_ab a.futPtr 0x478 8 0x72 0x480
  ipm have [u480_08, u488_6a] consuming [u480_72] by u_split_ab a.futPtr 0x480 8 0x6a 0x488
  ipm have [u488_69, u4f1_01] consuming [u488_6a] by u_split_ab a.futPtr 0x488 0x69 1 0x4f1
  -- Split hu00_a8 for ab 0 + 0x90 (8B) and hud8_ba8 for ab 0 + 0x3f0 (16B)
  ipm have [hu00_90, hu90_18] consuming [hu00_a8] by u_split (p := ab 0) (k := 0xa8) (m := 0x90) (n := 0x18) (by decide) rfl
  ipm have [hu90_08, hu98_10] consuming [hu90_18] by u_split_ab (ab 0) 0x90 8 0x10 0x98
  ipm have [hud8_318, hu3f0_890] consuming [hud8_ba8] by u_split_ab (ab 0) 0xd8 0x318 0x890 0x3f0
  ipm have [hu3f0_16, hu400_880] consuming [hu3f0_890] by u_split_ab (ab 0) 0x3f0 16 0x880 0x400
  -- Borrow baseKey & messageVersion from PreKeySignalMessageOwn
  ipm have [hbk, hver, hpm_w] consuming [hpm] by pksm_borrow_base_and_ver a.ctPtr dqCt pm innerAddrs
  v5_ipm_do (prog_enter; prog_steps)
  -- Rename b103's 11 stores cleanly before PublicKey::serialize
  dsimp only [Val.encodeLE, Val.asInt] at *
  ipm have h420 consuming [H] by Entails.rfl
  ipm have h418 consuming [H1] by Entails.rfl
  ipm have h410 consuming [H11] by Entails.rfl
  ipm have h408 consuming [H111] by Entails.rfl
  ipm have h400 consuming [H1111] by Entails.rfl
  ipm have h3f8 consuming [H11111] by Entails.rfl
  ipm have h480 consuming [H111111] by Entails.rfl
  ipm have h478 consuming [H1111111] by Entails.rfl
  ipm have h470 consuming [H11111111] by Entails.rfl
  ipm have h468 consuming [H111111111] by Entails.rfl
  ipm have h4f1_0 consuming [H1111111111] by Entails.rfl
  -- Call PublicKey::serialize (sym=7, cc=12, 1 -> 2)
  have hpa33 : mallocPhysCost 33 ≤ pa := Nat.le_trans (by decide : mallocPhysCost 33 ≤ 2200000) (by omega)
  have hsa33 : mallocSlotsCost 33 ≤ sa := Nat.le_trans (by decide : mallocSlotsCost 33 ≤ 128) (by omega)
  mdp_exec 7, 12, 1, 2,
    E.hproto.public_key_serialize_ok (a.ctPtr + 0xa8#64) dqCt pm.baseKey pa sa,
    publicKeySerializeSpec, [hbk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpa33, hsa33⟩
    ipm frame
  ipm intro pure pkPtr; ipm intro pure pkLen; ipm intro hser_post
  ipm have [hbk, hbox, hheap1] from hyp hser_post
  dsimp only [BoxSliceRegsOwn] at *
  have hser_len : pm.baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have hbox_eq :
      (⌜pm.baseKey.serialize.length < 2 ^ 63 ∧ pkPtr ≠ 0#64 ∧ pkPtr.toNat + pm.baseKey.serialize.length ≤ 2 ^ 64 ∧
          pkLen = BitVec.ofNat 64 pm.baseKey.serialize.length⌝ ∗
        ptsTo pkPtr .full pm.baseKey.serialize ∗
        (if pm.baseKey.serialize.length = 0 then emp else m.Block pkPtr pm.baseKey.serialize.length)) =
      (⌜33 < 2 ^ 63 ∧ pkPtr ≠ 0#64 ∧ pkPtr.toNat + 33 ≤ 2 ^ 64 ∧ pkLen = 33#64⌝ ∗
        ptsTo pkPtr .full pm.baseKey.serialize ∗ m.Block pkPtr 33) := by
    rw [hser_len]; simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  ipm have [pure hbox_p, hpk_pts, hpk_blk] consuming [hbox] by Entails.of_eq hbox_eq
  rcases hbox_p with ⟨_, hpk_ne, hpk_bnd, hpk_len_eq⟩
  subst hpk_len_eq
  -- Step to SessionRecord::promote_matching_session (sym=8, cc=13, 4:sret), then reclaim h4f1_0 / h4f2_0!
  v5_ipm_do prog_steps
  ipm update u4f1' consuming [h4f1_0] by u_reclaim1 _ _
  ipm have u488_6a' consuming [u488_69, u4f1'] by Entails.of_eq (uninit_merge_off a.futPtr 0x488 0x69 1 0x4f1 0x6a)
  ipm update u4f2' consuming [h4f2_0] by u_reclaim1 _ _
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hfut_al : a.futPtr.toNat % 8 = 0 := by have := ha.2.2.2.2.1; omega
  have hfe0_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by
    intro h; have := ha.2.2.2.1; bv_omega
  have hfe0_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by bv_omega
  have h3f0_16 : (ab 0 + 0x3f0#64).toNat + 16 ≤ 2 ^ 64 := ab0_bound hab (off := 0x3f0) (len := 16) (by omega)
  have h3f0_al : (ab 0 + 0x3f0#64).toNat % 8 = 0 := ab0_mod8 hab (off := 0x3f0) (by decide) (by omega)
  have hpa1_pm : pops.callPhys ≤ pa - mallocPhysCost 33 := by
    have : mallocPhysCost 33 ≤ 2200000 := by decide
    omega
  have hsa1_pm : pops.callSlots ≤ sa - mallocSlotsCost 33 := by
    have : mallocSlotsCost 33 ≤ 128 := by decide
    omega
  have hver_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 pm.messageVersion)) =
      BitVec.ofNat 64 pm.messageVersion.toNat := by bv_omega
  mdp_sret 8, 13, 4,
    E.hproto.session_record_promote_matching_ok (ab 0 + 0x3f0#64) (a.futPtr + 0xe0#64) pkPtr .full
      [] curr pm.messageVersion.toNat pm.baseKey.serialize
      (pa - mallocPhysCost 33) (sa - mallocSlotsCost 33),
    sessionRecordPromoteMatchingSpec, [hu3f0_16, hrec, hpk_pts, hheap1] by
    ipm goal split left []
    · ipm goal pure
      refine ⟨rfl, rfl, hver_eq, rfl, by rw [hser_len],
              Nat.lt_trans pm.messageVersion.isLt (by decide), by rw [hser_len]; decide,
              hfe0_ne, hfe0_al, hpm_bnd, h3f0_al, h3f0_16, by rw [hser_len]; exact hpk_bnd,
              hpa1_pm, hsa1_pm⟩
    · ipm frame
  ipm intro hpm_post
  ipm have ⟨pure paP, pure saP, pure hpP, hpm_res, hpk_pts', hheapP⟩ from hyp hpm_post
  rcases hpP with ⟨hpaP_ge, hsaP_ge⟩
  have hpaP_bound : pa - (2200000 + pops.callPhys) ≤ paP := by
    have : mallocPhysCost 33 ≤ 2200000 := by decide
    omega
  have hsaP_bound : sa - (128 + pops.callSlots) ≤ saP := by
    have : mallocSlotsCost 33 ≤ 128 := by decide
    omega
  -- Return hbk/hver to PreKeySignalMessageOwn
  ipm have hpm consuming [hbk, hver, hpm_w] by sepImp_mp_pair _ _ _
  -- Case split on pops.promoteMatch
  cases hpm_eq : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize with
  | none =>
    ipm have ⟨pure prev', pure curr', hpm_r, hrec'⟩ from hyp hpm_res
    dsimp only [PromoteMatchingResultOwn] at *
    ipm have ⟨pure sPtr, pure sBs, pure hs_p, hsPtr_pts, hsLen_pts, _hsBs_pts⟩ from hyp hpm_r
    rcases hs_p with ⟨_, hsPtr_ne, _, _⟩
    v5_ipm_do prog_steps
    have hne0 : (sPtr == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hsPtr_ne
    rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Step b104 -> b105 (dealloc pkPtr, 33B) -> b106 -> b235!
    have hsLen_a : ptsToU64 ((ab 0 + 0x3f0#64) + 8#64) .full (BitVec.ofNat 64 sBs.length) =
        ptsToU64 (ab 0 + 0x3f8#64) .full (BitVec.ofNat 64 sBs.length) := by
      rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega]
    ipm have hsLen' consuming [hsLen_pts] by Entails.of_eq hsLen_a
    ipm have hs90 consuming [H] by Entails.rfl
    v5_ipm_do (prog_enter; prog_steps_block)
    v5_ipm_do (prog_enter; prog_steps)
    ipm update hpk_u33 consuming [hpk_pts'] by forget_ptsTo_len pkPtr pm.baseKey.serialize 33 hser_len
    mdp_exec 1, 5, 3, 0, E.deallocOk pkPtr 33 paP saP, freeBlockNoRefundSpec,
      [hpk_u33, hpk_blk, hheapP] by
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpk_ne⟩
      ipm frame
    ipm intro hheapP'
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_enter; prog_steps_block)
    -- Now at b235 with copy-tag 20 error!
    let t40 := leBytes64 sPtr ++ (leBytes64 (BitVec.ofNat 64 sBs.length) ++
        (leBytes64 wD0 ++ (leBytes64 0#64 ++ leBytes64 wB0)))
    have htws := spe_copy_tail40_words sPtr (BitVec.ofNat 64 sBs.length) wD0 0#64 wB0
    have hfut250_48 : (a.futPtr + 0x250#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
    ipm have hspe_w by spe_copy20_sret_wand m.Block (a.futPtr + 0x250#64) t40 hfut250_48 htws.1
    have htag20 : (9223372036854775814#64 + 14#64 : BitVec 64) = speTagBaseWord + 20#64 := by decide
    rw [htag20]
    have : ∀ args, AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
          { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 235 args) :=
      fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
    ipm update ua8 consuming [ha8_v] by u_reclaim8 _ _
    ipm update ub8 consuming [hb8_v] by u_reclaim8 _ _
    ipm update uc0 consuming [hc0_v] by u_reclaim8 _ _
    ipm update uc8 consuming [hc8_v] by u_reclaim8 _ _
    ipm update u3f0 consuming [hsPtr_pts] by u_reclaim8 _ _
    ipm update u3f8 consuming [hsLen'] by u_reclaim8 _ _
    ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
    ipm have hub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
    ipm have hub8_18 consuming [hub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
    ipm have u3f0_16 consuming [u3f0, u3f8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
    ipm have ud8_400 consuming [hud8_318, u3f0_16] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 16 0x3f0 0x328)
    ipm have ud8_ba8 consuming [ud8_400, hu400_880] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x328 0x880 0x400 0xba8)
    have hsb0_eq : ptsToU64 (ab 0 + 0xb0#64) .full wB0 =
        ptsToU64 (ab 0 + 0xb0#64) .full (word64OfBytesLE (t40.drop 32) 0) := by rw [htws.2.2.2.2.2]
    have hsd0_eq : ptsToU64 (ab 0 + 0xd0#64) .full wD0 =
        ptsToU64 (ab 0 + 0xd0#64) .full (word64OfBytesLE (t40.drop 16) 0) := by rw [htws.2.2.2.1]
    ipm have hsb0' consuming [hb0_v] by Entails.of_eq hsb0_eq
    ipm have hsd0' consuming [hd0_v] by Entails.of_eq hsd0_eq
    have h235 := mdp_ppi_err_from_b235 E ab retPost tailPost a prev' curr' paP saP
      (speTagBaseWord + 20#64) 0#64 a.cxPtr (ab 0 + 3216#64) (BitVec.ofNat 64 sBs.length >>> 32) 0#64
      (sPtr >>> 32) sPtr (BitVec.ofNat 64 sBs.length)
      (tail40 := t40) ha (by decide) (by decide) htws.1
      (by rw [htws.2.1]) (by rw [htws.2.1])
      (by rw [htws.2.2.1]) (by rw [htws.2.2.1])
      (by rw [htws.2.2.2.2.1]) (by rw [htws.2.2.2.2.1]; decide)
    dsimp only [mdpWpBlock] at h235
    ipm goal apply by h235
    ipm goal split left [hctx]; · ipm goal exact hctx
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hf0, hargs, hrec', h250, h2c0, h2c1, u2c8, h330, u338, h388, h390, u391_07,
                         h3f8, h400, h408, h410, h418, h420, u428_40, h468, h470, h478, h480,
                         u398_60, u488_6a', u4f2', h4f3]
    · dsimp only [MdpPpiFutErrOwn, MdpPpiEnv, ptsToU64]; ipm frame
    ipm goal split left [hu00_90, hs90, hu98_18, hsb0', hub8_18, hsd0', ud8_ba8]
    · dsimp only [MdpPpiStackErrOwn, ptsToU64]; ipm frame
    ipm goal split left [hspe_w]
    · rw [show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega]; ipm goal exact hspe_w
    ipm goal split left [hheapP']; · ipm goal exact hheapP'
    ipm intro hex
    ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paP
    ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saP
    ipm goal apply hyp herr2
    ipm goal split left []; · ipm goal pure; exact ⟨Or.inl trivial, hpaP_bound, hsaP_bound⟩
    ipm frame
  | some p =>
    rcases p with ⟨matched, prev', curr'⟩
    have hdom := hdom_pm matched prev' curr' hpm_eq
    rcases hdom with ⟨hprev'_nil, hmatched_some⟩
    subst hprev'_nil
    ipm have [hpm_r, hrec'] from hyp hpm_res
    dsimp only [PromoteMatchingResultOwn] at *
    ipm have ⟨pure pad7m, pure hpm7, h0_pts, hmb_pts, hpad7m⟩ from hyp hpm_r
    rcases hpm7 with ⟨_, hlp7m⟩
    v5_ipm_do prog_steps
    ipm have hs90 consuming [H] by Entails.rfl
    have hmb_a : ptsToU8 ((ab 0 + 0x3f0#64) + 8#64) .full (if matched then 1#8 else 0#8) =
        ptsToU8 (ab 0 + 0x3f8#64) .full (if matched then 1#8 else 0#8) := by
      rw [show (ab 0 + 0x3f0#64) + 8#64 = ab 0 + 0x3f8#64 by bv_omega]
    ipm have hmb' consuming [hmb_pts] by Entails.of_eq hmb_a
    cases matched with
    | true =>
      rcases hmatched_some rfl with ⟨sd, hcurr'_eq⟩
      subst hcurr'_eq
      simp only [↓reduceIte, show ((1#8 : BitVec 8).zeroExtend 64 &&& 1#64 == 0#64) = false by decide,
                 Bool.false_eq_true]
      -- Step b108 -> b109 (dealloc pkPtr 33B) -> b110!
      v5_ipm_do (prog_enter; prog_steps_block)
      v5_ipm_do (prog_enter; prog_steps)
      ipm update hpk_u33 consuming [hpk_pts'] by forget_ptsTo_len pkPtr pm.baseKey.serialize 33 hser_len
      mdp_exec 1, 5, 3, 0, E.deallocOk pkPtr 33 paP saP, freeBlockNoRefundSpec,
        [hpk_u33, hpk_blk, hheapP] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpk_ne⟩
        ipm frame
      ipm intro hheapP'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      -- Reclaim ab 0 + 0xa8, 0xb8..0xd0, 0x3f0..0x400 while at b110 (starts with load!)
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 110 args) :=
        fun _ => mdp_wpBlock_elimBupd_of_pures_load
          [(.const .w64 1152#64, []), (.bin .add .w64, [10, 0])] .w64 0 _ (by rfl) (by rfl)
      ipm update ua8 consuming [ha8_v] by u_reclaim8 _ _
      ipm update ub8 consuming [hb8_v] by u_reclaim8 _ _
      ipm update uc0 consuming [hc0_v] by u_reclaim8 _ _
      ipm update uc8 consuming [hc8_v] by u_reclaim8 _ _
      ipm update u3f0 consuming [h0_pts] by u_reclaim8 _ _
      ipm update u3f8 consuming [hmb'] by u_reclaim1 _ _
      ipm update u3f9 consuming [hpad7m] by forget_ptsTo_len ((ab 0 + 0x3f0#64) + 9#64) pad7m 7 hlp7m
      have hu3f9_a : ptsToUninit ((ab 0 + 0x3f0#64) + 9#64) 7 = ptsToUninit (ab 0 + 0x3f9#64) 7 := by
        rw [show (ab 0 + 0x3f0#64) + 9#64 = ab 0 + 0x3f9#64 by bv_omega]
      ipm have u3f9' consuming [u3f9] by Entails.of_eq hu3f9_a
      ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
      ipm have hub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
      ipm have hub8_18 consuming [hub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
      ipm have u3f8_8 consuming [u3f8, u3f9'] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f8 1 7 0x3f9 8)
      ipm have u3f0_16 consuming [u3f0, u3f8_8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
      ipm have ud8_400 consuming [hud8_318, u3f0_16] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 16 0x3f0 0x328)
      ipm have ud8_ba8 consuming [ud8_400, hu400_880] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x328 0x880 0x400 0xba8)
      have hpaP_70 : mallocPhysCost 70 ≤ paP := by
        have h1 : mallocPhysCost 33 ≤ 1000000 := by decide
        have h2 : mallocPhysCost 70 ≤ 1000000 := by decide
        omega
      have hsaP_70 : mallocSlotsCost 70 ≤ saP := by
        have h1 : mallocSlotsCost 33 ≤ 32 := by decide
        have h2 : mallocSlotsCost 70 ≤ 32 := by decide
        omega
      have h110 := mdp_promote_matched_b110 E hab retPost tailPost a (pa := paP) (sa := saP)
        (wB0 := wB0) (wD0 := wD0) (v26 := 33#64) (v21 := pkPtr) (v23 := 0#64)
        (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) (sd := sd) (Frame := Frame)
        ha hpaP_70 hsaP_70
      dsimp only [mdpWpBlock] at h110
      ipm goal apply by h110
      ipm goal split left [hctx]; · ipm goal exact hctx
      ipm goal split left [hsret]; · ipm goal exact hsret
      ipm goal split left [hf0, hargs, hrec', h250, h2c0, h2c1, u2c8, h330, u338, h388, h390, u391_07,
                           h3f8, h400, h408, h410, h418, h420, u428_40, h468, h470, h478, h480,
                           u398_60, u488_6a', u4f2', h4f3]
      · dsimp only [MdpPpiFutErrOwn, MdpPpiEnv, ptsToU64]; ipm frame
      ipm goal split left [hpm]; · ipm goal exact hpm
      ipm goal split left [hu00_90]; · ipm goal exact hu00_90
      ipm goal split left [hs90]; · dsimp only [ptsToU64]; ipm goal exact hs90
      ipm goal split left [hu98_18]; · ipm goal exact hu98_18
      ipm goal split left [hb0_v]; · ipm goal exact hb0_v
      ipm goal split left [hub8_18]; · ipm goal exact hub8_18
      ipm goal split left [hd0_v]; · ipm goal exact hd0_v
      ipm goal split left [ud8_ba8]; · ipm goal exact ud8_ba8
      ipm goal split left [hheapP']; · ipm goal exact hheapP'
      ipm goal split left [hframe]; · ipm goal exact hframe
      ipm goal split left [herr_k]
      · ipm intro pure paE; ipm intro pure saE; ipm intro pure hpE
        ipm intro hex
        ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ paE
        ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ saE
        ipm goal apply hyp herr2
        ipm goal split left []
        · ipm goal pure
          have h1 : mallocPhysCost 33 ≤ 1000000 := by decide
          have h2 : mallocPhysCost 70 ≤ 1000000 := by decide
          have h3 : mallocSlotsCost 33 ≤ 32 := by decide
          have h4 : mallocSlotsCost 70 ≤ 32 := by decide
          exact ⟨Or.inr (Or.inr ⟨sd, rfl, hpE.1⟩), by omega, by omega⟩
        · ipm frame
      · ipm intro pure remIk; ipm intro pure pko20; ipm intro pure hpM
        ipm intro h243_in
        ipm have h1 consuming [hok_k] by AtomSep.sepForall_elim _ sd
        ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ remIk
        ipm have h3 consuming [h2] by AtomSep.sepForall_elim _ pko20
        ipm have h4 consuming [h3] by AtomSep.sepForall_elim _ paP
        ipm have h5 consuming [h4] by AtomSep.sepForall_elim _ saP
        ipm goal apply hyp h5
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, hpM.1, hpM.2.1, hpM.2.2, hpaP_bound, hsaP_bound⟩
        · ipm frame
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte,
                 show ((0#8 : BitVec 8).zeroExtend 64 &&& 1#64 == 0#64) = true by decide]
      -- Step b122 -> b123 (dealloc pkPtr 33B) -> b124!
      v5_ipm_do (prog_enter; prog_steps_block)
      v5_ipm_do (prog_enter; prog_steps)
      ipm update hpk_u33 consuming [hpk_pts'] by forget_ptsTo_len pkPtr pm.baseKey.serialize 33 hser_len
      mdp_exec 1, 5, 3, 0, E.deallocOk pkPtr 33 paP saP, freeBlockNoRefundSpec,
        [hpk_u33, hpk_blk, hheapP] by
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpk_ne⟩
        ipm frame
      ipm intro hheapP'
      dsimp only [ProofLib.V4.wpOps]; v5_ipm_do prog_term
      -- Reclaim ab 0 + 0x3f0..0x400 while at b124 (starts with load!)
      have : ∀ args, AtomSep.IPM.ElimBupd
          (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
            { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 124 args) :=
        fun _ => mdp_wpBlock_elimBupd_of_pures_load
          [(.const .w64 1128#64, []), (.bin .add .w64, [8, 0])] .w64 0 _ (by rfl) (by rfl)
      ipm update u3f0 consuming [h0_pts] by u_reclaim8 _ _
      ipm update u3f8 consuming [hmb'] by u_reclaim1 _ _
      ipm update u3f9 consuming [hpad7m] by forget_ptsTo_len ((ab 0 + 0x3f0#64) + 9#64) pad7m 7 hlp7m
      have hu3f9_a : ptsToUninit ((ab 0 + 0x3f0#64) + 9#64) 7 = ptsToUninit (ab 0 + 0x3f9#64) 7 := by
        rw [show (ab 0 + 0x3f0#64) + 9#64 = ab 0 + 0x3f9#64 by bv_omega]
      ipm have u3f9' consuming [u3f9] by Entails.of_eq hu3f9_a
      ipm have u3f8_8 consuming [u3f8, u3f9'] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f8 1 7 0x3f9 8)
      ipm have u3f0_16 consuming [u3f0, u3f8_8] by Entails.of_eq (uninit_merge_off (ab 0) 0x3f0 8 8 0x3f8 16)
      ipm have ud8_400 consuming [hud8_318, u3f0_16] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x318 16 0x3f0 0x328)
      ipm have ud8_ba8 consuming [ud8_400, hu400_880] by Entails.of_eq (uninit_merge_off (ab 0) 0xd8 0x328 0x880 0x400 0xba8)
      -- Step b124 (loads ctPtr from futPtr + 0x468, pm.messageVersion from ctPtr + 0xf0, cmp w9, #3)
      ipm have [hbk2, hver2, hpm_w2] consuming [hpm] by pksm_borrow_base_and_ver a.ctPtr dqCt pm innerAddrs
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm have hpm consuming [hbk2, hver2, hpm_w2] by sepImp_mp_pair _ _ _
      by_cases hv3 : pm.messageVersion = 3#8
      · rw [hv3]
        simp only [show (!(BitVec.truncate 32 (BitVec.zeroExtend 64 3#8) - 3#32 == 0#32)) = false by decide,
                   Bool.false_eq_true, ↓reduceIte]
        -- Reclaim ha8_v, hb8_v, hc0_v, hc8_v at b125 and apply mdp_err_str_b125!
        have : ∀ args, AtomSep.IPM.ElimBupd
            (ProofLib.V4.wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty (mdpEnvCtx pl ctx m pops sops)
              { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (mdpEnvCtx pl ctx m pops sops)
              { tlsBase := 0#64 } cliHsMsgDecryptPrekey_l1 ab retPost tailPost (fun o _ => onExit o) 125 args) :=
          fun _ => ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (fuel := 16) (by decide +kernel)⟩
        ipm update ua8 consuming [ha8_v] by u_reclaim8 _ _
        ipm update ub8 consuming [hb8_v] by u_reclaim8 _ _
        ipm update uc0 consuming [hc0_v] by u_reclaim8 _ _
        ipm update uc8 consuming [hc8_v] by u_reclaim8 _ _
        ipm have hu98_18 consuming [hu98_10, ua8] by Entails.of_eq (uninit_merge_off (ab 0) 0x98 0x10 8 0xa8 0x18)
        ipm have hub8_10 consuming [ub8, uc0] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 8 8 0xc0 16)
        ipm have hub8_18 consuming [hub8_10, uc8] by Entails.of_eq (uninit_merge_off (ab 0) 0xb8 16 8 0xc8 24)
        have hpaP_24 : mallocPhysCost 24 ≤ paP := by
          have h1 : mallocPhysCost 33 ≤ 1000000 := by decide
          have h2 : mallocPhysCost 24 ≤ 1000000 := by decide
          omega
        have hsaP_24 : mallocSlotsCost 24 ≤ saP := by
          have h1 : mallocSlotsCost 33 ≤ 32 := by decide
          have h2 : mallocSlotsCost 24 ≤ 32 := by decide
          omega
        have h125 := mdp_err_str_b125 E hab retPost tailPost a (pa := paP) (sa := saP)
          (wB0 := wB0) (wD0 := wD0) (prev := []) (curr := curr') ha hpaP_24 hsaP_24
        dsimp only [mdpWpBlock] at h125
        ipm goal apply by h125
        ipm goal split left [hctx]; · ipm goal exact hctx
        ipm goal split left [hsret]; · ipm goal exact hsret
        ipm goal split left [hf0, hargs, hrec', h250, h2c0, h2c1, u2c8, h330, u338, h388, h390, u391_07,
                             h3f8, h400, h408, h410, h418, h420, u428_40, h468, h470, h478, h480,
                             u398_60, u488_6a', u4f2', h4f3]
        · dsimp only [MdpPpiFutErrOwn, MdpPpiEnv, ptsToU64]; ipm frame
        ipm goal split left [hu00_90]; · ipm goal exact hu00_90
        ipm goal split left [hs90]; · dsimp only [ptsToU64]; ipm goal exact hs90
        ipm goal split left [hu98_18]; · ipm goal exact hu98_18
        ipm goal split left [hb0_v]; · ipm goal exact hb0_v
        ipm goal split left [hub8_18]; · ipm goal exact hub8_18
        ipm goal split left [hd0_v]; · ipm goal exact hd0_v
        ipm goal split left [ud8_ba8]; · ipm goal exact ud8_ba8
        ipm goal split left [hheapP']; · ipm goal exact hheapP'
        ipm intro hex
        ipm have herr1 consuming [herr_k] by AtomSep.sepForall_elim _ (paP - mallocPhysCost 24)
        ipm have herr2 consuming [herr1] by AtomSep.sepForall_elim _ (saP - mallocSlotsCost 24)
        ipm goal apply hyp herr2
        ipm goal split left []
        · ipm goal pure
          have h1 : mallocPhysCost 33 ≤ 1000000 := by decide
          have h2 : mallocPhysCost 24 ≤ 1000000 := by decide
          have h3 : mallocSlotsCost 33 ≤ 32 := by decide
          have h4 : mallocSlotsCost 24 ≤ 32 := by decide
          exact ⟨Or.inr (Or.inl ⟨curr', rfl, trivial⟩), by omega, by omega⟩
        · ipm frame
      · have hne3 : (!(BitVec.truncate 32 (BitVec.zeroExtend 64 pm.messageVersion) - 3#32 == 0#32)) = true := by
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          intro h; apply hv3; bv_omega
        rw [hne3]; simp only [↓reduceIte]
        -- Hand off cleanly to b173 (Front2b)!
        ipm have h1 consuming [hunm_k] by AtomSep.sepForall_elim _ curr'
        ipm have h2 consuming [h1] by AtomSep.sepForall_elim _ paP
        ipm have h3 consuming [h2] by AtomSep.sepForall_elim _ saP
        ipm goal apply hyp h3
        ipm goal split left []; · ipm goal pure; exact ⟨rfl, hv3, hpaP_bound, hsaP_bound⟩
        dsimp only [MdpPpiFutErrOwn, MdpPpiEnv, ptsToU64]
        ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
