/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign

/-!
# Algebraic Commutation and Attacker-Knowledge Preservation for `projTerm` / `unprojTerm`

Proves:
1. 12-theory algebraic commutation and `SafeTerm`/`FillAllowed` preservation for `projTerm`
   (`dh`, `X25519`, `Spqr`, `SymEnc.symDec`, `PQKem.kemDecap`, `Signature.verify`, `TrWire`,
   `parseTrSignalMsg` on `computeMac`-tailed terms);
2. Protocol key-schedule and `TRState` projection (`projRecvChain`, `projDRState`, `projTRState`);
3. Modular 29-rule induction `composed_attackerKnows_ind` over `DY.Bytes.AttackerKnows`;
4. Forward attacker-knowledge preservation `projTerm_attackerKnows_inv` (`AttackerKnows trN` →
   `SafeTerm`, `NoIkBInUnwrap`, `FillAllowed`, `EncapKnown`, and `(projTerm cfg b).AttackerKnows tr0`);
5. Reverse attacker-knowledge preservation `unprojTerm_attackerKnows` (`AttackerKnows tr0` →
   `(unprojTerm cfg (·.AttackerKnows trN) b).AttackerKnows trN`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg

open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (litOf randTerm spqrHeaded)
open DY.Libsignal.Composed.Refinement.Keygen (spqrHeadedKg)
open DY.Libsignal.PQXDH (HandshakeKeys encodeEC encodeKEM pqxdhIkm pqxdhKdf)
open DY.Libsignal.TripleRatchet (
  DRState MessageKeys RecvChain TRSignalMsg TRState
  chainKeyAt computeMac consumeMessageKey createChain findRecvChain
  hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac initAliceState initBobState
  kdfCk kdfRk lit litByte parseTrSignalMsg pushRecvChain recvHalfStep
  setRecvChain skippedSeeds spqrA2B spqrB2A trHonestWireMsg trMsgKeys
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd (
  attackerKnows_concat attackerKnows_litOf composedBytes_ind concat_inj
  tagTerm tagTerm_attackerKnows tagTerm_view?_none termDepth termDepth_sym zeroList zeroListList
  zeroPad zeroTree zeroTree_closed
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs (
  ProjCfg SafeTerm isFillKemPk isFillKemRej isFillSign isFillTerm projTerm unprojTerm
  projTerm_concat projTerm_dhPk projTerm_dh_pack projTerm_kdf projTerm_kemEncap
  projTerm_kemPk projTerm_kemRej projTerm_kemSS projTerm_lit projTerm_rand
  projTerm_sign projTerm_spqrChainKey projTerm_spqrInit projTerm_spqrRecvKey
  projTerm_spqrRecvSt projTerm_spqrSendKey projTerm_spqrSendMsg projTerm_spqrSendSt
  projTerm_sym projTerm_trWire projTerm_trunc projTerm_var projTerm_vk
  safeTerm_concat safeTerm_dhPk safeTerm_dh_pack safeTerm_kdf safeTerm_kemEncap
  safeTerm_kemPk safeTerm_kemRej safeTerm_kemSS safeTerm_lit safeTerm_rand
  safeTerm_sign safeTerm_spqrChainKey safeTerm_spqrInit safeTerm_spqrRecvKey
  safeTerm_spqrRecvSt safeTerm_spqrSendKey safeTerm_spqrSendMsg safeTerm_spqrSendSt
  safeTerm_sym safeTerm_trWire safeTerm_trunc safeTerm_var safeTerm_vk
  unprojTerm_concat unprojTerm_dhPk unprojTerm_dh_pack unprojTerm_kdf
  unprojTerm_kemEncap unprojTerm_kemPk unprojTerm_kemRej unprojTerm_kemSS
  unprojTerm_lit unprojTerm_rand unprojTerm_sign unprojTerm_spqrChainKey
  unprojTerm_spqrInit unprojTerm_spqrRecvKey unprojTerm_spqrRecvSt
  unprojTerm_spqrSendKey unprojTerm_spqrSendMsg unprojTerm_spqrSendSt
  unprojTerm_sym unprojTerm_trWire unprojTerm_trunc unprojTerm_var unprojTerm_vk
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs.ProjCfg
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj (
  FillAllowed fillAllowed_concat fillAllowed_dhPk fillAllowed_dh_pack fillAllowed_kdf
  fillAllowed_kemEncap fillAllowed_kemPk fillAllowed_kemRej fillAllowed_kemSS
  fillAllowed_lit fillAllowed_rand fillAllowed_sign fillAllowed_spqrChainKey
  fillAllowed_spqrInit fillAllowed_spqrRecvKey fillAllowed_spqrRecvSt
  fillAllowed_spqrSendKey fillAllowed_spqrSendMsg fillAllowed_spqrSendSt
  fillAllowed_sym fillAllowed_trWire fillAllowed_trunc fillAllowed_var
  fillAllowed_vk fillPayload_attackerKnows projTerm_inj projTerm_literalToBytes
  projTerm_randTerm safeTerm_randTerm setupPayload_attackerKnows unprojTerm_dh
  unprojTerm_literalToBytes unprojTerm_projTerm unprojTerm_randTerm
)

/-! ## 1. 12-Theory Algebraic Commutation and Safety for `projTerm` -/

theorem safeTerm_literalToBytes (cfg : ProjCfg) (b : ByteArray) :
    SafeTerm cfg (DY.Literal.literalToBytes b) := by
  change SafeTerm cfg ({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack
  rw [safeTerm_lit]; trivial

theorem fillAllowed_literalToBytes (cfg : ProjCfg) (af : DY.Bytes → Prop) (b : ByteArray) :
    FillAllowed cfg af (DY.Literal.literalToBytes b) := by
  change FillAllowed cfg af ({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack
  rw [fillAllowed_lit]; trivial

theorem safeTerm_dh (cfg : ProjCfg) {a b : DY.Bytes}
    (ha : SafeTerm cfg a) (hb : SafeTerm cfg b) :
    SafeTerm cfg (DY.DiffieHellman.dh a b) := by
  have hb_ne : b ≠ randTerm cfg.baseA 32 := by
    intro h; rw [h, safeTerm_randTerm] at hb; exact hb.2.2.2.1 rfl
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [safeTerm_dh_pack]; dsimp only
    refine ⟨fun s hs => ?_, Or.inr ⟨ha, hb⟩⟩
    rw [hs] at hv
    change ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
      DY.DiffieHellman.DhPk.SubF = none at hv
    rw [DY.BytesView.view_pack] at hv; cases hv
  | some x =>
    have ha_eq : a = DY.DiffieHellman.dhPk x.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only
    by_cases hle : b ≤ x.sk
    · simp only [hle, ↓reduceIte]
      rw [safeTerm_dh_pack]; dsimp only
      refine ⟨fun s hs => ?_, Or.inr ⟨by change SafeTerm cfg (DY.DiffieHellman.dhPk x.sk); rw [← ha_eq]; exact ha, hb⟩⟩
      have hseq : s = x.sk := (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)).symm
      rw [hseq]; exact hle
    · simp only [hle, ↓reduceIte]
      have hle' : x.sk ≤ b := (Std.Total.total (r := (· ≤ ·)) b x.sk).resolve_left hle
      rw [safeTerm_dh_pack]; dsimp only
      refine ⟨fun s hs => ?_, ?_⟩
      · have hseq : s = b := (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)).symm
        rw [hseq]; exact hle'
      · by_cases hbase : x.sk = randTerm cfg.baseA 32
        · left
          refine ⟨hbase, b, rfl, ?_, hb_ne⟩
          change SafeTerm cfg (DY.DiffieHellman.dhPk b)
          rw [safeTerm_dhPk]; exact Or.inr hb
        · right
          rw [ha_eq, safeTerm_dhPk] at ha
          refine ⟨?_, ha.resolve_left hbase⟩
          change SafeTerm cfg (DY.DiffieHellman.dhPk b)
          rw [safeTerm_dhPk]; exact Or.inr hb

theorem projTerm_dh (cfg : ProjCfg) {a b : DY.Bytes} (hb : b ≠ randTerm cfg.baseA 32) :
    projTerm cfg (DY.DiffieHellman.dh a b) =
      DY.DiffieHellman.dh (projTerm cfg a) (projTerm cfg b) := by
  conv => lhs; simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [projTerm_dh_pack]
    simp only [hb, ↓reduceIte]
  | some x =>
    have ha_eq : a = DY.DiffieHellman.dhPk x.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only
    by_cases hle : b ≤ x.sk
    · simp only [hle, ↓reduceIte]
      rw [projTerm_dh_pack]; dsimp only
      simp only [hb, ↓reduceIte]
      rw [ha_eq]; rfl
    · simp only [hle, ↓reduceIte]
      rw [projTerm_dh_pack]; dsimp only
      by_cases hbase : x.sk = randTerm cfg.baseA 32
      · simp only [hbase, ↓reduceIte]
        have hv2 : ({ sk := b } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
            DY.DiffieHellman.DhPk.SubF = some ⟨b⟩ := DY.BytesView.view_pack _
        rw [hv2]; dsimp only
        rw [ha_eq, hbase, projTerm_dhPk]
        simp only [↓reduceIte]
      · simp only [hbase, ↓reduceIte]
        change DY.DiffieHellman.dh (projTerm cfg (DY.DiffieHellman.dhPk b)) (projTerm cfg x.sk) = _
        rw [ha_eq, projTerm_dhPk, projTerm_dhPk]
        simp only [hb, hbase, ↓reduceIte]
        exact DY.DiffieHellman.dh_commutes (projTerm cfg b) (projTerm cfg x.sk)

private def ciRand : DY.Bytes.PartialFunction DY.Random.Random Nat := fun _ _ => 0
private def ciLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF Nat := fun _ _ => 1
private def ciConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Nat := fun _ _ => 2
private def ciDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF Nat := fun _ _ => 3
private def ciDh : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF Nat := fun _ _ => 4
private def ciKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF Nat := fun _ _ => 5
private def ciSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Nat := fun _ _ => 6
private def ciTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF Nat := fun _ _ => 7
private def ciVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Nat := fun _ _ => 8
private def ciKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF Nat := fun _ _ => 9
private def ciKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF Nat := fun _ _ => 10
private def ciKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF Nat := fun _ _ => 11
private def ciKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF Nat := fun _ _ => 12
private def ciVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF Nat := fun _ _ => 13
private def ciSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF Nat := fun _ _ => 14
private def ciSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Nat := fun _ _ => 15
private def ciSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Nat := fun _ _ => 16
private def ciSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF Nat := fun _ _ => 17
private def ciSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF Nat := fun _ _ => 18
private def ciSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Nat := fun _ _ => 19
private def ciSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF Nat := fun _ _ => 20
private def ciSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF Nat := fun _ _ => 21
private def ciTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Nat := fun _ _ => 22

private abbrev ciLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Nat
  | 0 => ciLit
private abbrev ciConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Nat
  | 0 => ciConcat
private abbrev ciDhFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Nat
  | 0 => ciDhPk
  | 1 => ciDh
private abbrev ciKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Nat
  | 0 => ciKdf
private abbrev ciSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Nat
  | 0 => ciSym
private abbrev ciTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Nat
  | 0 => ciTrunc
private abbrev ciVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Nat
  | 0 => ciVar
private abbrev ciKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Nat
  | 0 => ciKemPk
  | 1 => ciKemEncap
  | 2 => ciKemSS
  | 3 => ciKemRej
private abbrev ciSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Nat
  | 0 => ciVk
  | 1 => ciSign
private abbrev ciSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Nat
  | 0 => ciSpqrInit
  | 1 => ciSpqrSendSt
  | 2 => ciSpqrSendKey
  | 3 => ciSpqrSendMsg
  | 4 => ciSpqrRecvSt
  | 5 => ciSpqrRecvKey
  | 6 => ciSpqrChainKey
private abbrev ciTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Nat
  | 0 => ciTrWire

private abbrev ciAllFuns :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Nat
  | 0 => ciRand
  | 1 => DY.Bytes.PartialFunction.combine ciLitFuns
  | 2 => DY.Bytes.PartialFunction.combine ciConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine ciDhFuns
  | 4 => DY.Bytes.PartialFunction.combine ciKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine ciSymFuns
  | 6 => DY.Bytes.PartialFunction.combine ciTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine ciVarFuns
  | 8 => DY.Bytes.PartialFunction.combine ciKemFuns
  | 9 => DY.Bytes.PartialFunction.combine ciSigFuns
  | 10 => DY.Bytes.PartialFunction.combine ciSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine ciTrWireFuns

private abbrev ctorFn : DY.Bytes.Function Nat := DY.Bytes.PartialFunction.combine ciAllFuns

private def ctorIdx (t : DY.Bytes) : Nat := t.rec ctorFn

section CtorIdxUnfold
unseal DY.Bytes

private theorem rec_eq_ctorFn {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F Nat) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf ctorFn := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [ctorFn, ciAllFuns, ciLitFuns, ciConcatFuns,
        ciDhFuns, ciKdfFuns, ciSymFuns, ciTruncFuns, ciVarFuns, ciKemFuns,
        ciSigFuns, ciSpqrFuns, ciTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    ctorIdx (DY.BytesView.pack x) = pf x (fun y _ => ctorIdx y) :=
  @DY.Bytes.rec_eq _ F _ _ Nat pf ctorFn hsub x

private theorem ctorIdx_rand (x : DY.Random.Random DY.Bytes) : ctorIdx x.pack = 0 :=
  rec_eq_ctorFn ciRand x
private theorem ctorIdx_lit (x : DY.Literal.Literal.SubF DY.Bytes) : ctorIdx x.pack = 1 :=
  rec_eq_ctorFn ciLit x
private theorem ctorIdx_concat (x : DY.Concat.Concat.SubF DY.Bytes) : ctorIdx x.pack = 2 :=
  rec_eq_ctorFn ciConcat x
private theorem ctorIdx_dhPk (x : DY.DiffieHellman.DhPk.SubF DY.Bytes) : ctorIdx x.pack = 3 :=
  rec_eq_ctorFn ciDhPk x
private theorem ctorIdx_dh (x : DY.DiffieHellman.Dh.SubF DY.Bytes) : ctorIdx x.pack = 4 :=
  rec_eq_ctorFn ciDh x
private theorem ctorIdx_kdf (x : DY.KdfExtract.KdfExtract.SubF DY.Bytes) : ctorIdx x.pack = 5 :=
  rec_eq_ctorFn ciKdf x
private theorem ctorIdx_sym (x : DY.SymEnc.Enc.SubF DY.Bytes) : ctorIdx x.pack = 6 :=
  rec_eq_ctorFn ciSym x
private theorem ctorIdx_trunc (x : DY.Trunc.Trunc8.SubF DY.Bytes) : ctorIdx x.pack = 7 :=
  rec_eq_ctorFn ciTrunc x
private theorem ctorIdx_var (x : DY.X25519.Variant.SubF DY.Bytes) : ctorIdx x.pack = 8 :=
  rec_eq_ctorFn ciVar x
private theorem ctorIdx_kemPk (x : DY.PQKem.Pk.SubF DY.Bytes) : ctorIdx x.pack = 9 :=
  rec_eq_ctorFn ciKemPk x
private theorem ctorIdx_kemEncap (x : DY.PQKem.Encap.SubF DY.Bytes) : ctorIdx x.pack = 10 :=
  rec_eq_ctorFn ciKemEncap x
private theorem ctorIdx_kemSS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) : ctorIdx x.pack = 11 :=
  rec_eq_ctorFn ciKemSS x
private theorem ctorIdx_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) : ctorIdx x.pack = 12 :=
  rec_eq_ctorFn ciKemRej x
private theorem ctorIdx_vk (x : DY.Signature.Vk.SubF DY.Bytes) : ctorIdx x.pack = 13 :=
  rec_eq_ctorFn ciVk x
private theorem ctorIdx_sign (x : DY.Signature.Sign.SubF DY.Bytes) : ctorIdx x.pack = 14 :=
  rec_eq_ctorFn ciSign x
private theorem ctorIdx_spqrInit (x : DY.Spqr.InitState.SubF DY.Bytes) : ctorIdx x.pack = 15 :=
  rec_eq_ctorFn ciSpqrInit x
private theorem ctorIdx_spqrSendSt (x : DY.Spqr.SendState.SubF DY.Bytes) : ctorIdx x.pack = 16 :=
  rec_eq_ctorFn ciSpqrSendSt x
private theorem ctorIdx_spqrSendKey (x : DY.Spqr.SendKey.SubF DY.Bytes) : ctorIdx x.pack = 17 :=
  rec_eq_ctorFn ciSpqrSendKey x
private theorem ctorIdx_spqrSendMsg (x : DY.Spqr.SendMsg.SubF DY.Bytes) : ctorIdx x.pack = 18 :=
  rec_eq_ctorFn ciSpqrSendMsg x
private theorem ctorIdx_spqrRecvSt (x : DY.Spqr.RecvState.SubF DY.Bytes) : ctorIdx x.pack = 19 :=
  rec_eq_ctorFn ciSpqrRecvSt x
private theorem ctorIdx_spqrRecvKey (x : DY.Spqr.RecvKey.SubF DY.Bytes) : ctorIdx x.pack = 20 :=
  rec_eq_ctorFn ciSpqrRecvKey x
private theorem ctorIdx_spqrChainKey (x : DY.Spqr.ChainKey.SubF DY.Bytes) : ctorIdx x.pack = 21 :=
  rec_eq_ctorFn ciSpqrChainKey x
private theorem ctorIdx_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) : ctorIdx x.pack = 22 :=
  rec_eq_ctorFn ciTrWire x

end CtorIdxUnfold

private theorem ctorIdx_concat_fun (l r : DY.Bytes) : ctorIdx (DY.Concat.concat l r) = 2 :=
  ctorIdx_concat ⟨l, r⟩
private theorem ctorIdx_tagTerm (M : Nat) (pay : DY.Bytes) (v : HwBytes) :
    ctorIdx (tagTerm M pay v) = 2 := ctorIdx_concat _
private theorem ctorIdx_dhPk_fun (s : DY.Bytes) : ctorIdx (DY.DiffieHellman.dhPk s) = 3 :=
  ctorIdx_dhPk ⟨s⟩
private theorem ctorIdx_kdf_fun (s i : DY.Bytes) : ctorIdx (DY.KdfExtract.kdfExtract s i) = 5 :=
  ctorIdx_kdf ⟨s, i⟩
private theorem ctorIdx_sym_fun (k i m : DY.Bytes) : ctorIdx (DY.SymEnc.symEnc k i m) = 6 :=
  ctorIdx_sym ⟨k, i, m⟩
private theorem ctorIdx_trunc_fun (m : DY.Bytes) : ctorIdx (DY.Trunc.trunc8 m) = 7 :=
  ctorIdx_trunc ⟨m⟩
private theorem ctorIdx_kemPk_fun (s : DY.Bytes) : ctorIdx (DY.PQKem.kemPk s) = 9 :=
  ctorIdx_kemPk ⟨s⟩
private theorem ctorIdx_vk_fun (s : DY.Bytes) : ctorIdx (DY.Signature.vk s) = 13 :=
  ctorIdx_vk ⟨s⟩
private theorem ctorIdx_sign_fun (sk nonce msg : DY.Bytes) :
    ctorIdx (DY.Signature.sign sk nonce msg) = 14 :=
  ctorIdx_sign ⟨sk, nonce, msg⟩

private theorem ctorIdx_dh_fun (p s : DY.Bytes) : ctorIdx (DY.DiffieHellman.dh p s) = 4 := by
  simp only [DY.DiffieHellman.dh]
  cases p.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact ctorIdx_dh _
  | some _ => dsimp only; split <;> exact ctorIdx_dh _

private theorem ctorIdx_elim (t : DY.Bytes) :
    (ctorIdx t = 0 → (t.view? DY.Random.Random).isSome = true) ∧
    (ctorIdx t = 1 → (t.view? DY.Literal.Literal.SubF).isSome = true) ∧
    (ctorIdx t = 6 → (t.view? DY.SymEnc.Enc.SubF).isSome = true) ∧
    (ctorIdx t = 8 → (t.view? DY.X25519.Variant.SubF).isSome = true) ∧
    (ctorIdx t = 9 → (t.view? DY.PQKem.Pk.SubF).isSome = true) ∧
    (ctorIdx t = 10 → (t.view? DY.PQKem.Encap.SubF).isSome = true) ∧
    (ctorIdx t = 15 → (t.view? DY.Spqr.InitState.SubF).isSome = true) ∧
    (ctorIdx t = 16 → (t.view? DY.Spqr.SendState.SubF).isSome = true) ∧
    (ctorIdx t = 17 → (t.view? DY.Spqr.SendKey.SubF).isSome = true) ∧
    (ctorIdx t = 18 → (t.view? DY.Spqr.SendMsg.SubF).isSome = true) ∧
    (ctorIdx t = 19 → (t.view? DY.Spqr.RecvState.SubF).isSome = true) ∧
    (ctorIdx t = 20 → (t.view? DY.Spqr.RecvKey.SubF).isSome = true) ∧
    (ctorIdx t = 21 → (t.view? DY.Spqr.ChainKey.SubF).isSome = true) ∧
    (ctorIdx t = 22 → (t.view? DY.TrWire.TrWireMsg.SubF).isSome = true) := by
  refine composedBytes_ind
    (P := fun u =>
      (ctorIdx u = 0 → (u.view? DY.Random.Random).isSome = true) ∧
      (ctorIdx u = 1 → (u.view? DY.Literal.Literal.SubF).isSome = true) ∧
      (ctorIdx u = 6 → (u.view? DY.SymEnc.Enc.SubF).isSome = true) ∧
      (ctorIdx u = 8 → (u.view? DY.X25519.Variant.SubF).isSome = true) ∧
      (ctorIdx u = 9 → (u.view? DY.PQKem.Pk.SubF).isSome = true) ∧
      (ctorIdx u = 10 → (u.view? DY.PQKem.Encap.SubF).isSome = true) ∧
      (ctorIdx u = 15 → (u.view? DY.Spqr.InitState.SubF).isSome = true) ∧
      (ctorIdx u = 16 → (u.view? DY.Spqr.SendState.SubF).isSome = true) ∧
      (ctorIdx u = 17 → (u.view? DY.Spqr.SendKey.SubF).isSome = true) ∧
      (ctorIdx u = 18 → (u.view? DY.Spqr.SendMsg.SubF).isSome = true) ∧
      (ctorIdx u = 19 → (u.view? DY.Spqr.RecvState.SubF).isSome = true) ∧
      (ctorIdx u = 20 → (u.view? DY.Spqr.RecvKey.SubF).isSome = true) ∧
      (ctorIdx u = 21 → (u.view? DY.Spqr.ChainKey.SubF).isSome = true) ∧
      (ctorIdx u = 22 → (u.view? DY.TrWire.TrWireMsg.SubF).isSome = true))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; simp only [ctorIdx_rand, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x; simp only [ctorIdx_lit, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_concat, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _; simp only [ctorIdx_dhPk, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _ _; simp only [ctorIdx_dh, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _ _; simp only [ctorIdx_kdf, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _ _ _; simp only [ctorIdx_sym, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _; simp only [ctorIdx_trunc, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _; simp only [ctorIdx_var, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _; simp only [ctorIdx_kemPk, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_kemEncap, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_kemSS, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _ _; simp only [ctorIdx_kemRej, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _; simp only [ctorIdx_vk, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _ _ _; simp only [ctorIdx_sign, Nat.reduceEqDiff, false_implies, and_self]
  · intro x _ _; simp only [ctorIdx_spqrInit, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrSendSt, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrSendKey, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrSendMsg, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrRecvSt, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _; simp only [ctorIdx_spqrRecvKey, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _ _; simp only [ctorIdx_spqrChainKey, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]
  · intro x _ _ _; simp only [ctorIdx_trWire, DY.BytesView.view_pack, Option.isSome_some, Nat.reduceEqDiff, false_implies, implies_true, and_self]

private theorem projTerm_ctorIdx (cfg : ProjCfg) (t : DY.Bytes) :
    ctorIdx (projTerm cfg t) = ctorIdx t ∨ ctorIdx (projTerm cfg t) = 2 := by
  refine composedBytes_ind
    (P := fun u => ctorIdx (projTerm cfg u) = ctorIdx u ∨ ctorIdx (projTerm cfg u) = 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; left; rw [projTerm_rand]
  · intro x; left; rw [projTerm_lit]
  · intro x _ _; right; change ctorIdx (projTerm cfg (DY.Concat.concat x.lhs x.rhs)) = 2; rw [projTerm_concat]; exact ctorIdx_concat _
  · intro x _; have hx : x.pack = DY.DiffieHellman.dhPk x.sk := rfl; rw [hx, projTerm_dhPk]
    split
    · right; unfold tSpkA; exact ctorIdx_tagTerm _ _ _
    · left; rw [ctorIdx_dhPk_fun, ctorIdx_dhPk_fun]
  · intro x _ _; left; rw [projTerm_dh_pack, ctorIdx_dh]
    split
    · cases x.pk.view? DY.DiffieHellman.DhPk.SubF <;> exact ctorIdx_dh_fun _ _
    · exact ctorIdx_dh_fun _ _
  · intro x _ _; left; change ctorIdx (projTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm)) = _; rw [projTerm_kdf, ctorIdx_kdf_fun, ctorIdx_kdf]
  · intro x _ _ _; left; change ctorIdx (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg)) = _; rw [projTerm_sym, ctorIdx_sym_fun, ctorIdx_sym]
  · intro x _; left; change ctorIdx (projTerm cfg (DY.Trunc.trunc8 x.input)) = _; rw [projTerm_trunc, ctorIdx_trunc_fun, ctorIdx_trunc]
  · intro x _; left; rw [projTerm_var, ctorIdx_var, ctorIdx_var]
  · intro x _; have hx : x.pack = DY.PQKem.kemPk x.sk := rfl; rw [hx, projTerm_kemPk]
    split; · right; unfold tPqA; exact ctorIdx_tagTerm _ _ _
    split; · right; unfold tOtB; exact ctorIdx_tagTerm _ _ _
    split; · right; exact ctorIdx_tagTerm _ _ _
    left; rw [ctorIdx_kemPk_fun, ctorIdx_kemPk_fun]
  · intro x _ _; left; rw [projTerm_kemEncap, ctorIdx_kemEncap, ctorIdx_kemEncap]
  · intro x _ _; left; rw [projTerm_kemSS, ctorIdx_kemSS, ctorIdx_kemSS]
  · intro x _ _; rw [projTerm_kemRej]
    split
    · right; exact ctorIdx_tagTerm _ _ _
    · left; rw [ctorIdx_kemRej, ctorIdx_kemRej]
  · intro x _; left; change ctorIdx (projTerm cfg (DY.Signature.vk x.sk)) = _; rw [projTerm_vk, ctorIdx_vk_fun, ctorIdx_vk]
  · intro x _ _ _; rw [projTerm_sign]
    split; · right; unfold tSigSpkA; exact ctorIdx_tagTerm _ _ _
    split; · right; unfold tSigPqA; exact ctorIdx_tagTerm _ _ _
    split; · right; unfold tSigOtB; exact ctorIdx_tagTerm _ _ _
    split; · right; exact ctorIdx_tagTerm _ _ _
    left; rw [ctorIdx_sign_fun, ctorIdx_sign]
  · intro x _ _; left; rw [projTerm_spqrInit, ctorIdx_spqrInit, ctorIdx_spqrInit]
  · intro x _ _; left; rw [projTerm_spqrSendSt, ctorIdx_spqrSendSt, ctorIdx_spqrSendSt]
  · intro x _ _; left; rw [projTerm_spqrSendKey, ctorIdx_spqrSendKey, ctorIdx_spqrSendKey]
  · intro x _ _; left; rw [projTerm_spqrSendMsg, ctorIdx_spqrSendMsg, ctorIdx_spqrSendMsg]
  · intro x _ _; left; rw [projTerm_spqrRecvSt, ctorIdx_spqrRecvSt, ctorIdx_spqrRecvSt]
  · intro x _ _; left; rw [projTerm_spqrRecvKey, ctorIdx_spqrRecvKey, ctorIdx_spqrRecvKey]
  · intro x _ _ _; left; rw [projTerm_spqrChainKey, ctorIdx_spqrChainKey, ctorIdx_spqrChainKey]
  · intro x _ _ _; left; rw [projTerm_trWire, ctorIdx_trWire, ctorIdx_trWire]

private theorem projTerm_view?_eq_none_of_ctorIdx
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (k : Nat) (hk_ne2 : k ≠ 2)
    (hSome : ∀ x : F DY.Bytes, ctorIdx (DY.BytesView.pack x) = k)
    (hInv : ∀ t : DY.Bytes, ctorIdx t = k → (t.view? F).isSome = true)
    (cfg : ProjCfg) (t : DY.Bytes) (hv : t.view? F = none) :
    (projTerm cfg t).view? F = none := by
  have ht_ne : ctorIdx t ≠ k := fun heq => by
    have hs := hInv t heq; rw [hv] at hs; cases hs
  have hp_ne : ctorIdx (projTerm cfg t) ≠ k := by
    rcases projTerm_ctorIdx cfg t with h | h <;> omega
  cases hvp : (projTerm cfg t).view? F with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? F (projTerm cfg t)
    rw [hvp] at hp
    exact absurd (hp ▸ hSome x) hp_ne

/-- Helper proving `(projTerm cfg t).view? F = (t.view? F).map g` whenever `t.view? F = none`
forces `(projTerm cfg t).view? F = none` and `F`-packed terms map via `g`. -/
private theorem projTerm_view?_eq_map {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (g : F DY.Bytes → F DY.Bytes) (cfg : ProjCfg)
    (hSome : ∀ x : F DY.Bytes, projTerm cfg (DY.BytesView.pack x) = DY.BytesView.pack (g x))
    (hNone : ∀ t : DY.Bytes, t.view? F = none → (projTerm cfg t).view? F = none)
    (t : DY.Bytes) :
    (projTerm cfg t).view? F = (t.view? F).map g := by
  cases hv : t.view? F with
  | none => exact hNone t hv
  | some x =>
    have hp := DY.Bytes.pack_view? F t
    rw [hv] at hp
    rw [← hp, hSome x, DY.BytesView.view_pack]
    rfl

theorem projTerm_view?_rand (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Random.Random = t.view? DY.Random.Random := by
  have h := projTerm_view?_eq_map id cfg (fun x => projTerm_rand cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 0 (by omega) ctorIdx_rand (fun u => (ctorIdx_elim u).1) cfg) t
  simpa using h

theorem projTerm_eq_randTerm_iff (cfg : ProjCfg) (t : DY.Bytes) (i n : Nat) :
    projTerm cfg t = randTerm i n ↔ t = randTerm i n := by
  constructor
  · intro h
    have hv := projTerm_view?_rand cfg t
    rw [h] at hv
    have hvr : (randTerm i n).view? DY.Random.Random = some ⟨i, n⟩ := DY.BytesView.view_pack _
    rw [hvr] at hv
    have hp := DY.Bytes.pack_view? DY.Random.Random t
    rw [← hv] at hp
    exact hp.symm
  · rintro rfl; exact projTerm_randTerm cfg i n

theorem projTerm_view?_lit (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Literal.Literal.SubF = t.view? DY.Literal.Literal.SubF := by
  have h := projTerm_view?_eq_map id cfg (fun x => projTerm_lit cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 1 (by omega) ctorIdx_lit (fun u => (ctorIdx_elim u).2.1) cfg) t
  simpa using h

theorem projTerm_bytesToLiteral (cfg : ProjCfg) (t : DY.Bytes) :
    DY.Literal.bytesToLiteral (projTerm cfg t) = DY.Literal.bytesToLiteral t := by
  simp only [DY.Literal.bytesToLiteral, projTerm_view?_lit]

theorem projTerm_view?_var (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.X25519.Variant.SubF =
      (t.view? DY.X25519.Variant.SubF).map (fun x => { x with key := projTerm cfg x.key }) :=
  projTerm_view?_eq_map (fun x => { x with key := projTerm cfg x.key }) cfg
    (fun x => projTerm_var cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 8 (by omega) ctorIdx_var (fun u => (ctorIdx_elim u).2.2.2.1) cfg) t

theorem projTerm_normalizeX25519Key (cfg : ProjCfg) (t : DY.Bytes) :
    projTerm cfg (DY.X25519.normalizeX25519Key t) =
      DY.X25519.normalizeX25519Key (projTerm cfg t) := by
  simp only [DY.X25519.normalizeX25519Key, projTerm_view?_var]
  cases t.view? DY.X25519.Variant.SubF <;> rfl

theorem projTerm_x25519TorsionVariant (cfg : ProjCfg) (t : DY.Bytes) (v : Fin 4) (tor : Fin 8) :
    projTerm cfg (DY.X25519.x25519TorsionVariant t v tor) =
      DY.X25519.x25519TorsionVariant (projTerm cfg t) v tor := by
  simp only [DY.X25519.x25519TorsionVariant]
  split
  · exact projTerm_normalizeX25519Key cfg t
  · rw [projTerm_var, projTerm_normalizeX25519Key]

theorem projTerm_x25519LowOrder (cfg : ProjCfg) (t : DY.Bytes) :
    DY.X25519.x25519LowOrder (projTerm cfg t) = DY.X25519.x25519LowOrder t := by
  simp only [DY.X25519.x25519LowOrder, ← projTerm_normalizeX25519Key, projTerm_bytesToLiteral]

theorem projTerm_isCanonicalKey (cfg : ProjCfg) (t : DY.Bytes) :
    DY.X25519.isCanonicalKey (projTerm cfg t) = DY.X25519.isCanonicalKey t := by
  simp only [DY.X25519.isCanonicalKey, projTerm_view?_var, projTerm_x25519LowOrder]
  cases t.view? DY.X25519.Variant.SubF <;> rfl

theorem projTerm_agree (cfg : ProjCfg) {a b : DY.Bytes} (hb : b ≠ randTerm cfg.baseA 32) :
    projTerm cfg (DY.X25519.agree a b) =
      DY.X25519.agree (projTerm cfg a) (projTerm cfg b) := by
  simp only [DY.X25519.agree, projTerm_dh cfg hb, projTerm_normalizeX25519Key]

theorem safeTerm_normalizeX25519Key (cfg : ProjCfg) {t : DY.Bytes} (ht : SafeTerm cfg t) :
    SafeTerm cfg (DY.X25519.normalizeX25519Key t) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : t.view? DY.X25519.Variant.SubF with
  | none => exact ht
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
    rw [hv] at hp; rw [← hp, safeTerm_var] at ht; exact ht

theorem safeTerm_x25519TorsionVariant (cfg : ProjCfg) {t : DY.Bytes} (v : Fin 4) (tor : Fin 8)
    (ht : SafeTerm cfg t) :
    SafeTerm cfg (DY.X25519.x25519TorsionVariant t v tor) := by
  unfold DY.X25519.x25519TorsionVariant
  split
  · exact safeTerm_normalizeX25519Key cfg ht
  · rw [safeTerm_var]; exact safeTerm_normalizeX25519Key cfg ht

theorem safeTerm_agree (cfg : ProjCfg) {a b : DY.Bytes}
    (ha : SafeTerm cfg a) (hb : SafeTerm cfg b) :
    SafeTerm cfg (DY.X25519.agree a b) :=
  safeTerm_dh cfg (safeTerm_normalizeX25519Key cfg ha) hb

theorem projTerm_view?_spqrInit (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Spqr.InitState.SubF =
      (t.view? DY.Spqr.InitState.SubF).map
        (fun x => { authKey := projTerm cfg x.authKey, params := projTerm cfg x.params }) :=
  projTerm_view?_eq_map
    (fun x => { authKey := projTerm cfg x.authKey, params := projTerm cfg x.params }) cfg
    (fun x => projTerm_spqrInit cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 15 (by omega) ctorIdx_spqrInit
      (fun u => (ctorIdx_elim u).2.2.2.2.2.2.1) cfg) t

theorem projTerm_view?_spqrSendSt (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Spqr.SendState.SubF =
      (t.view? DY.Spqr.SendState.SubF).map
        (fun x => { st := projTerm cfg x.st, coins := projTerm cfg x.coins }) :=
  projTerm_view?_eq_map
    (fun x => { st := projTerm cfg x.st, coins := projTerm cfg x.coins }) cfg
    (fun x => projTerm_spqrSendSt cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 16 (by omega) ctorIdx_spqrSendSt
      (fun u => (ctorIdx_elim u).2.2.2.2.2.2.2.1) cfg) t

theorem projTerm_view?_spqrSendKey (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Spqr.SendKey.SubF =
      (t.view? DY.Spqr.SendKey.SubF).map
        (fun x => { st := projTerm cfg x.st, coins := projTerm cfg x.coins }) :=
  projTerm_view?_eq_map
    (fun x => { st := projTerm cfg x.st, coins := projTerm cfg x.coins }) cfg
    (fun x => projTerm_spqrSendKey cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 17 (by omega) ctorIdx_spqrSendKey
      (fun u => (ctorIdx_elim u).2.2.2.2.2.2.2.2.1) cfg) t

theorem projTerm_view?_spqrSendMsg (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Spqr.SendMsg.SubF =
      (t.view? DY.Spqr.SendMsg.SubF).map
        (fun x => { st := projTerm cfg x.st, coins := projTerm cfg x.coins }) :=
  projTerm_view?_eq_map
    (fun x => { st := projTerm cfg x.st, coins := projTerm cfg x.coins }) cfg
    (fun x => projTerm_spqrSendMsg cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 18 (by omega) ctorIdx_spqrSendMsg
      (fun u => (ctorIdx_elim u).2.2.2.2.2.2.2.2.2.1) cfg) t

theorem projTerm_view?_spqrRecvSt (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Spqr.RecvState.SubF =
      (t.view? DY.Spqr.RecvState.SubF).map
        (fun x => { st := projTerm cfg x.st, msg := projTerm cfg x.msg }) :=
  projTerm_view?_eq_map
    (fun x => { st := projTerm cfg x.st, msg := projTerm cfg x.msg }) cfg
    (fun x => projTerm_spqrRecvSt cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 19 (by omega) ctorIdx_spqrRecvSt
      (fun u => (ctorIdx_elim u).2.2.2.2.2.2.2.2.2.2.1) cfg) t

theorem projTerm_view?_spqrRecvKey (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Spqr.RecvKey.SubF =
      (t.view? DY.Spqr.RecvKey.SubF).map
        (fun x => { st := projTerm cfg x.st, msg := projTerm cfg x.msg }) :=
  projTerm_view?_eq_map
    (fun x => { st := projTerm cfg x.st, msg := projTerm cfg x.msg }) cfg
    (fun x => projTerm_spqrRecvKey cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 20 (by omega) ctorIdx_spqrRecvKey
      (fun u => (ctorIdx_elim u).2.2.2.2.2.2.2.2.2.2.2.1) cfg) t

theorem projTerm_view?_spqrChainKey (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Spqr.ChainKey.SubF =
      (t.view? DY.Spqr.ChainKey.SubF).map
        (fun x => { authKey := projTerm cfg x.authKey, params := projTerm cfg x.params,
                    idx := projTerm cfg x.idx }) :=
  projTerm_view?_eq_map
    (fun x => { authKey := projTerm cfg x.authKey, params := projTerm cfg x.params,
                idx := projTerm cfg x.idx }) cfg
    (fun x => projTerm_spqrChainKey cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 21 (by omega) ctorIdx_spqrChainKey
      (fun u => (ctorIdx_elim u).2.2.2.2.2.2.2.2.2.2.2.2.1) cfg) t

theorem projTerm_spqrHeaded (cfg : ProjCfg) (t : DY.Bytes) :
    spqrHeaded (projTerm cfg t) = spqrHeaded t := by
  simp only [spqrHeaded, projTerm_view?_spqrInit, projTerm_view?_spqrSendSt,
    projTerm_view?_spqrSendKey, projTerm_view?_spqrSendMsg, projTerm_view?_spqrRecvSt,
    projTerm_view?_spqrRecvKey, projTerm_view?_spqrChainKey, Option.isSome_map]

theorem projTerm_spqrHeadedKg (cfg : ProjCfg) (t : DY.Bytes) :
    spqrHeadedKg (projTerm cfg t) = spqrHeadedKg t :=
  projTerm_spqrHeaded cfg t

theorem projTerm_spqrEmptyMsg (cfg : ProjCfg) (t : DY.Bytes) :
    DY.Spqr.spqrEmptyMsg (projTerm cfg t) = DY.Spqr.spqrEmptyMsg t := by
  simp only [DY.Spqr.spqrEmptyMsg, projTerm_bytesToLiteral]

theorem projTerm_spqrParamsDir? (cfg : ProjCfg) (t : DY.Bytes) :
    DY.Spqr.spqrParamsDir? (projTerm cfg t) = DY.Spqr.spqrParamsDir? t := by
  simp only [DY.Spqr.spqrParamsDir?, projTerm_bytesToLiteral]

theorem projTerm_spqrSend (cfg : ProjCfg) (st coins : DY.Bytes) :
    (projTerm cfg (DY.Spqr.spqrSend st coins).1,
     projTerm cfg (DY.Spqr.spqrSend st coins).2.1,
     projTerm cfg (DY.Spqr.spqrSend st coins).2.2) =
    DY.Spqr.spqrSend (projTerm cfg st) (projTerm cfg coins) := by
  simp only [DY.Spqr.spqrSend, projTerm_view?_spqrInit]
  cases st.view? DY.Spqr.InitState.SubF with
  | none =>
    simp only [Option.map_none, projTerm_spqrSendSt, projTerm_spqrSendKey, projTerm_spqrSendMsg]
  | some x =>
    simp only [Option.map_some, DY.Spqr.spqrChainKey, DY.Spqr.encodeSpqrIndexTerm,
      projTerm_spqrSendSt, projTerm_spqrChainKey, projTerm_spqrSendMsg, projTerm_literalToBytes]

theorem projTerm_spqrRecv (cfg : ProjCfg) (st msg : DY.Bytes) (idx : UInt32) :
    (DY.Spqr.spqrRecv st msg idx).map (fun r => (projTerm cfg r.1, projTerm cfg r.2)) =
      DY.Spqr.spqrRecv (projTerm cfg st) (projTerm cfg msg) idx := by
  simp only [DY.Spqr.spqrRecv, projTerm_spqrEmptyMsg, projTerm_view?_spqrInit]
  cases hemp : DY.Spqr.spqrEmptyMsg msg with
  | true => simp only [↓reduceIte, Option.map_none]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.view? DY.Spqr.InitState.SubF with
    | none =>
      simp only [Option.map_none, Option.map_some, projTerm_spqrRecvSt, projTerm_spqrRecvKey]
    | some x =>
      simp only [Option.map_some, projTerm_spqrParamsDir?]
      cases DY.Spqr.spqrParamsDir? x.params with
      | none => rfl
      | some dir =>
        simp only [Option.map_some, projTerm_spqrRecvSt]
        by_cases h0 : idx = 0
        · simp only [h0, ↓reduceIte, DY.Spqr.zeroKey, projTerm_literalToBytes]
        · simp only [h0, ↓reduceIte, DY.Spqr.spqrChainKey, DY.Spqr.encodeSpqrDirectionParams,
            DY.Spqr.encodeSpqrIndexTerm, projTerm_spqrChainKey, projTerm_literalToBytes]

theorem safeTerm_spqrSend (cfg : ProjCfg) {st coins : DY.Bytes}
    (hst : SafeTerm cfg st) (hcoins : SafeTerm cfg coins) :
    SafeTerm cfg (DY.Spqr.spqrSend st coins).1 ∧
    SafeTerm cfg (DY.Spqr.spqrSend st coins).2.1 ∧
    SafeTerm cfg (DY.Spqr.spqrSend st coins).2.2 := by
  simp only [DY.Spqr.spqrSend]
  refine ⟨by rw [safeTerm_spqrSendSt]; exact ⟨hst, hcoins⟩, ?_,
          by rw [safeTerm_spqrSendMsg]; exact ⟨hst, hcoins⟩⟩
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none => rw [safeTerm_spqrSendKey]; exact ⟨hst, hcoins⟩
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp; rw [← hp, safeTerm_spqrInit] at hst
    unfold DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrIndexTerm
    rw [safeTerm_spqrChainKey]
    exact ⟨hst.1, hst.2, safeTerm_literalToBytes cfg _⟩

theorem safeTerm_spqrRecv (cfg : ProjCfg) {st msg : DY.Bytes} {idx : UInt32}
    {r : DY.Bytes × DY.Bytes}
    (hst : SafeTerm cfg st) (hmsg : SafeTerm cfg msg)
    (h : DY.Spqr.spqrRecv st msg idx = some r) :
    SafeTerm cfg r.1 ∧ SafeTerm cfg r.2 := by
  unfold DY.Spqr.spqrRecv at h
  split at h
  · cases h
  · cases hv : st.view? DY.Spqr.InitState.SubF with
    | none =>
      rw [hv] at h; injection h with hr; rw [← hr]
      exact ⟨by rw [safeTerm_spqrRecvSt]; exact ⟨hst, hmsg⟩,
             by rw [safeTerm_spqrRecvKey]; exact ⟨hst, hmsg⟩⟩
    | some x =>
      rw [hv] at h; dsimp only at h
      cases hd : DY.Spqr.spqrParamsDir? x.params with
      | none => rw [hd] at h; cases h
      | some dir =>
        rw [hd] at h; injection h with hr; rw [← hr]
        refine ⟨by rw [safeTerm_spqrRecvSt]; exact ⟨hst, hmsg⟩, ?_⟩
        split
        · exact safeTerm_literalToBytes cfg _
        · have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
          rw [hv] at hp; rw [← hp, safeTerm_spqrInit] at hst
          unfold DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrDirectionParams DY.Spqr.encodeSpqrIndexTerm
          rw [safeTerm_spqrChainKey]
          exact ⟨hst.1, safeTerm_literalToBytes cfg _, safeTerm_literalToBytes cfg _⟩

theorem projTerm_view?_symEnc (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.SymEnc.Enc.SubF =
      (t.view? DY.SymEnc.Enc.SubF).map
        (fun x => { key := projTerm cfg x.key, iv := projTerm cfg x.iv, msg := projTerm cfg x.msg }) :=
  projTerm_view?_eq_map
    (fun x => { key := projTerm cfg x.key, iv := projTerm cfg x.iv, msg := projTerm cfg x.msg }) cfg
    (fun x => projTerm_sym cfg x.key x.iv x.msg)
    (projTerm_view?_eq_none_of_ctorIdx 6 (by omega) ctorIdx_sym
      (fun u => (ctorIdx_elim u).2.2.1) cfg) t

theorem projTerm_symDec_some (cfg : ProjCfg) {k iv ct msg : DY.Bytes}
    (h : DY.SymEnc.symDec k iv ct = some msg) :
    DY.SymEnc.symDec (projTerm cfg k) (projTerm cfg iv) (projTerm cfg ct) =
      some (projTerm cfg msg) := by
  have hct := DY.SymEnc.symDec_eq_some k iv ct msg h
  rw [hct, projTerm_sym]
  exact DY.SymEnc.symDec_symEnc _ _ _

theorem projTerm_symDec (cfg : ProjCfg) (hM : 1 ≤ cfg.M) {k iv ct : DY.Bytes}
    (hsk : SafeTerm cfg k) (hdk : termDepth k ≤ cfg.M)
    (hsiv : SafeTerm cfg iv) (hdiv : termDepth iv ≤ cfg.M)
    (hsct : SafeTerm cfg ct) (hdct : termDepth ct ≤ cfg.M) :
    (DY.SymEnc.symDec k iv ct).map (projTerm cfg) =
      DY.SymEnc.symDec (projTerm cfg k) (projTerm cfg iv) (projTerm cfg ct) := by
  simp only [DY.SymEnc.symDec, projTerm_view?_symEnc]
  cases hv : ct.view? DY.SymEnc.Enc.SubF with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    rw [hv] at hp
    rw [← hp] at hsct
    change SafeTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg) at hsct
    rw [safeTerm_sym] at hsct
    have hdx1 : termDepth x.key ≤ cfg.M := by
      rw [← hp] at hdct
      change termDepth (DY.SymEnc.symEnc x.key x.iv x.msg) ≤ cfg.M at hdct
      rw [termDepth_sym] at hdct; omega
    have hdx2 : termDepth x.iv ≤ cfg.M := by
      rw [← hp] at hdct
      change termDepth (DY.SymEnc.symEnc x.key x.iv x.msg) ≤ cfg.M at hdct
      rw [termDepth_sym] at hdct; omega
    simp only [Option.map_some]
    by_cases h1 : k = x.key ∧ iv = x.iv
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, Option.map_some]
    · have h2 : ¬ (projTerm cfg k = projTerm cfg x.key ∧ projTerm cfg iv = projTerm cfg x.iv) := by
        rintro ⟨hk, hiv⟩
        exact h1 ⟨projTerm_inj cfg hM hsk hdk hsct.1 hdx1 hk,
                  projTerm_inj cfg hM hsiv hdiv hsct.2.1 hdx2 hiv⟩
      simp only [h1, h2, ↓reduceIte, Option.map_none]

theorem projTerm_view?_kemEncap (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.PQKem.Encap.SubF =
      (t.view? DY.PQKem.Encap.SubF).map
        (fun x => { pk := projTerm cfg x.pk, entropy := projTerm cfg x.entropy }) :=
  projTerm_view?_eq_map
    (fun x => { pk := projTerm cfg x.pk, entropy := projTerm cfg x.entropy }) cfg
    (fun x => projTerm_kemEncap cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 10 (by omega) ctorIdx_kemEncap
      (fun u => (ctorIdx_elim u).2.2.2.2.2.1) cfg) t

theorem projTerm_kemPk_eq_bob_iff (cfg : ProjCfg) (pk : DY.Bytes) :
    projTerm cfg pk = DY.PQKem.kemPk (randTerm 16 64) ↔ pk = DY.PQKem.kemPk (randTerm 16 64) := by
  constructor
  · intro h
    have hv : (projTerm cfg pk).view? DY.PQKem.Pk.SubF = some ⟨randTerm 16 64⟩ := by
      rw [h]; exact DY.BytesView.view_pack _
    have hpk_is_pk : ∃ s, pk = DY.PQKem.kemPk s := by
      cases hvp : pk.view? DY.PQKem.Pk.SubF with
      | some x =>
        have hp := DY.Bytes.pack_view? DY.PQKem.Pk.SubF pk
        rw [hvp] at hp; exact ⟨x.sk, hp.symm⟩
      | none =>
        have hnone : (projTerm cfg pk).view? DY.PQKem.Pk.SubF = none :=
          projTerm_view?_eq_none_of_ctorIdx 9 (by omega) ctorIdx_kemPk
            (fun u => (ctorIdx_elim u).2.2.2.2.1) cfg pk hvp
        rw [hnone] at hv; cases hv
    obtain ⟨s, rfl⟩ := hpk_is_pk
    rw [projTerm_kemPk] at hv
    split at hv
    · unfold tPqA at hv; rw [tagTerm_view?_none DY.PQKem.Pk.SubF] at hv; cases hv
    · split at hv
      · unfold tOtB at hv; rw [tagTerm_view?_none DY.PQKem.Pk.SubF] at hv; cases hv
      · split at hv
        · rw [tagTerm_view?_none DY.PQKem.Pk.SubF] at hv; cases hv
        · change ({ sk := projTerm cfg s } : DY.PQKem.Pk.SubF DY.Bytes).pack.view?
            DY.PQKem.Pk.SubF = some ⟨randTerm 16 64⟩ at hv
          rw [DY.BytesView.view_pack] at hv
          injection hv with hsub
          have hs : projTerm cfg s = randTerm 16 64 := congrArg DY.PQKem.Pk.SubF.sk hsub
          rw [projTerm_eq_randTerm_iff] at hs
          rw [hs]
  · rintro rfl
    have hneA : randTerm 16 64 ≠ randTerm (cfg.baseA + 6) 64 := by
      intro he; have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
      dsimp only at hts; unfold baseA at hts; split at hts <;> omega
    have hne26 : randTerm 16 64 ≠ randTerm 26 64 := by
      intro he; have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
      dsimp only at hts; omega
    have hnf : ¬ isFillKemPk cfg (randTerm 16 64) := fun hm => hm.1 rfl
    rw [projTerm_kemPk]
    simp only [hneA, hne26, hnf, and_false, ↓reduceIte, projTerm_randTerm]

/-- Unconditional commutation of `projTerm` with Bob's last-resort Kyber decapsulation
(`randTerm 16 64`). -/
theorem projTerm_kemDecap_bob (cfg : ProjCfg) (ct : DY.Bytes) :
    (DY.PQKem.kemDecap (randTerm 16 64) ct : Option DY.Bytes).map (projTerm cfg) =
      DY.PQKem.kemDecap (randTerm 16 64) (projTerm cfg ct) := by
  simp only [DY.PQKem.kemDecap, projTerm_view?_kemEncap]
  cases ct.view? DY.PQKem.Encap.SubF with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    by_cases hpk : x.pk = DY.PQKem.kemPk (randTerm 16 64)
    · have hpk' : projTerm cfg x.pk = DY.PQKem.kemPk (randTerm 16 64) :=
        (projTerm_kemPk_eq_bob_iff cfg x.pk).mpr hpk
      have hv : (DY.PQKem.kemPk (randTerm 16 64)).view? DY.PQKem.Pk.SubF = some ⟨randTerm 16 64⟩ :=
        DY.BytesView.view_pack _
      rw [hpk', hpk, hv]
      simp only [↓reduceIte, Option.map_some, projTerm_kemSS]
      rw [← hpk, hpk', hpk]
    · have hpk' : projTerm cfg x.pk ≠ DY.PQKem.kemPk (randTerm 16 64) :=
        fun heq => hpk ((projTerm_kemPk_eq_bob_iff cfg x.pk).mp heq)
      have hvL : ∀ s : DY.PQKem.Pk.SubF DY.Bytes,
          x.pk.view? DY.PQKem.Pk.SubF = some s → randTerm 16 64 ≠ s.sk := by
        intro ⟨sk'⟩ hv heq
        dsimp only at heq
        apply hpk
        have hp := DY.Bytes.pack_view? DY.PQKem.Pk.SubF x.pk
        rw [hv] at hp; dsimp only at hp; rw [← heq] at hp; exact hp.symm
      have hvR : ∀ s : DY.PQKem.Pk.SubF DY.Bytes,
          (projTerm cfg x.pk).view? DY.PQKem.Pk.SubF = some s → randTerm 16 64 ≠ s.sk := by
        intro ⟨sk'⟩ hv heq
        dsimp only at heq
        apply hpk'
        have hp := DY.Bytes.pack_view? DY.PQKem.Pk.SubF (projTerm cfg x.pk)
        rw [hv] at hp; dsimp only at hp; rw [← heq] at hp; exact hp.symm
      cases h1 : x.pk.view? DY.PQKem.Pk.SubF with
      | none =>
        cases h2 : (projTerm cfg x.pk).view? DY.PQKem.Pk.SubF with
        | none => rfl
        | some s2 => simp only [hvR s2 h2, ↓reduceIte, Option.map_none]
      | some s1 =>
        simp only [hvL s1 h1, ↓reduceIte, Option.map_none]
        cases h2 : (projTerm cfg x.pk).view? DY.PQKem.Pk.SubF with
        | none => rfl
        | some s2 => simp only [hvR s2 h2, ↓reduceIte]

theorem projTerm_view?_trWire (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.TrWire.TrWireMsg.SubF =
      (t.view? DY.TrWire.TrWireMsg.SubF).map
        (fun x => { x with senderRatchetKey := projTerm cfg x.senderRatchetKey,
                           ciphertext := projTerm cfg x.ciphertext,
                           pqRatchet := projTerm cfg x.pqRatchet }) :=
  projTerm_view?_eq_map
    (fun x => { x with senderRatchetKey := projTerm cfg x.senderRatchetKey,
                       ciphertext := projTerm cfg x.ciphertext,
                       pqRatchet := projTerm cfg x.pqRatchet }) cfg
    (fun x => projTerm_trWire cfg x)
    (projTerm_view?_eq_none_of_ctorIdx 22 (by omega) ctorIdx_trWire
      (fun u => (ctorIdx_elim u).2.2.2.2.2.2.2.2.2.2.2.2.2) cfg) t

theorem projTerm_trWireMsgFields? (cfg : ProjCfg) (t : DY.Bytes) :
    DY.TrWire.trWireMsgFields? (projTerm cfg t) =
      (DY.TrWire.trWireMsgFields? t).map
        (fun x => { x with senderRatchetKey := projTerm cfg x.senderRatchetKey,
                           ciphertext := projTerm cfg x.ciphertext,
                           pqRatchet := projTerm cfg x.pqRatchet }) :=
  projTerm_view?_trWire cfg t

section KdfLengthHelper
unseal DY.Bytes

theorem kdfExtract_length (salt ikm : DY.Bytes) :
    (DY.KdfExtract.kdfExtract salt ikm).length = 32 := by
  have h : DY.Bytes.length (({ salt, ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack) = 32 := by
    rw [DY.Bytes.length.eq]
    exact DY.KdfExtract.KdfExtract.SubF.length_eq_1 { salt, ikm } _
  exact h

end KdfLengthHelper

theorem computeMac_length (macKey senderIk receiverIk wire : DY.Bytes) :
    (computeMac macKey senderIk receiverIk wire).length = 8 := by
  unfold computeMac hmac
  rw [DY.Trunc.length_trunc8, kdfExtract_length]
  rfl

theorem projTerm_computeMac (cfg : ProjCfg) (macKey senderIk receiverIk wire : DY.Bytes) :
    projTerm cfg (computeMac macKey senderIk receiverIk wire) =
      computeMac (projTerm cfg macKey) (projTerm cfg senderIk) (projTerm cfg receiverIk)
        (projTerm cfg wire) := by
  simp only [computeMac, hmac, projTerm_trunc, projTerm_kdf, projTerm_concat]

/-- Project a decoded `TRSignalMsg` via `projTerm cfg`. -/
@[expose] noncomputable def projTRSignalMsg (cfg : ProjCfg) (msg : TRSignalMsg) : TRSignalMsg :=
  { wire := projTerm cfg msg.wire
    mac := projTerm cfg msg.mac
    version := msg.version
    ratchetKey := projTerm cfg msg.ratchetKey
    counter := msg.counter
    ciphertext := projTerm cfg msg.ciphertext
    pqRatchet := projTerm cfg msg.pqRatchet }

theorem projTerm_parseTrSignalMsg_of_mac_length8 (cfg : ProjCfg) {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg)
    (hlen : (projTerm cfg msg.mac).length = 8) :
    parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) := by
  unfold parseTrSignalMsg at hp ⊢
  rcases hsplit : DY.Concat.split t (t.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsplit] at hp; cases hp
  · rw [hsplit] at hp; dsimp only [bind, Option.bind] at hp
    rcases hwf : DY.TrWire.trWireMsgFields? wire with _ | x
    · rw [hwf] at hp; cases hp
    · rw [hwf] at hp
      injection hp with hmsg
      subst hmsg
      have hcat : DY.Concat.concat wire mac = t :=
        DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsplit
      rw [← hcat, projTerm_concat]
      have hsub : (DY.Concat.concat (projTerm cfg wire) (projTerm cfg mac)).length -
          DY.Trunc.trunc8Length = (projTerm cfg wire).length := by
        rw [DY.Concat.length_concat, hlen]; unfold DY.Trunc.trunc8Length; omega
      rw [hsub, DY.Concat.split_concat]
      dsimp only [bind, Option.bind]
      rw [projTerm_trWireMsgFields?, hwf]
      rfl

theorem projTerm_parseTrSignalMsg_computeMac (cfg : ProjCfg) {t : DY.Bytes} {msg : TRSignalMsg}
    {mk sIk rIk w : DY.Bytes}
    (hp : parseTrSignalMsg t = some msg)
    (hmac : msg.mac = computeMac mk sIk rIk w) :
    parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) :=
  projTerm_parseTrSignalMsg_of_mac_length8 cfg hp (by
    rw [hmac, projTerm_computeMac, computeMac_length])

/-- Any `SafeTerm` signature verified under Bob's identity verification key `vk (randTerm 5 32)`
must be one of Bob's three setup signatures (`bobSpkSigTerm`, `bobLrPqSigTerm`, or `extraSigOtB`). -/
theorem safeTerm_verify_bob_eq_true (cfg : ProjCfg) {msg sig : DY.Bytes}
    (hsig : SafeTerm cfg sig)
    (hver : DY.Signature.verify (DY.Signature.vk (randTerm 5 32)) msg sig = true) :
    (sig = bobSpkSigTerm ∧ msg = encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) ∨
    (sig = bobLrPqSigTerm ∧ msg = encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) ∨
    (cfg.w.withOpk = true ∧ sig = extraSigOtB ∧
      msg = encodeKEM (DY.PQKem.kemPk (randTerm 26 64))) := by
  simp only [DY.Signature.verify] at hver
  cases hv : sig.view? DY.Signature.Sign.SubF with
  | none => rw [hv] at hver; cases hver
  | some x =>
    rw [hv] at hver
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
    obtain ⟨hmsg, hvk⟩ := hver
    have hsk : x.sk = randTerm 5 32 :=
      (congrArg DY.Signature.Vk.SubF.sk (DY.BytesView.pack_inj.mp hvk)).symm
    have hp := DY.Bytes.pack_view? DY.Signature.Sign.SubF sig
    rw [hv] at hp
    rw [← hp, safeTerm_sign] at hsig
    have h0ne5 : randTerm 0 32 ≠ randTerm 5 32 := by
      intro he; have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
      dsimp only at hts; omega
    rcases hsig with hA1 | hA2 | ⟨hw, hOt⟩ | hSpk | hPq | ⟨hne5, _, _, _⟩
    · exfalso
      have hsk0 : x.sk = randTerm 0 32 :=
        congrArg DY.Signature.Sign.SubF.sk (DY.BytesView.pack_inj.mp hA1)
      exact h0ne5 (hsk0.symm.trans hsk)
    · exfalso
      have hsk0 : x.sk = randTerm 0 32 :=
        congrArg DY.Signature.Sign.SubF.sk (DY.BytesView.pack_inj.mp hA2)
      exact h0ne5 (hsk0.symm.trans hsk)
    · right; right
      have hm : x.msg = encodeKEM (DY.PQKem.kemPk (randTerm 26 64)) :=
        congrArg DY.Signature.Sign.SubF.msg (DY.BytesView.pack_inj.mp hOt)
      exact ⟨hw, hp.symm.trans hOt, hmsg.trans hm⟩
    · left
      have hm : x.msg = encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)) :=
        congrArg DY.Signature.Sign.SubF.msg (DY.BytesView.pack_inj.mp hSpk)
      exact ⟨hp.symm.trans hSpk, hmsg.trans hm⟩
    · right; left
      have hm : x.msg = encodeKEM (DY.PQKem.kemPk (randTerm 16 64)) :=
        congrArg DY.Signature.Sign.SubF.msg (DY.BytesView.pack_inj.mp hPq)
      exact ⟨hp.symm.trans hPq, hmsg.trans hm⟩
    · exact absurd hsk hne5

/-! ## 2. Protocol Key-Schedule and State Projection -/

@[expose] noncomputable def projRecvChain (cfg : ProjCfg) (c : RecvChain) : RecvChain :=
  { c with ratchetKey := projTerm cfg c.ratchetKey, chainKey := projTerm cfg c.chainKey }

@[expose] noncomputable def projDRState (cfg : ProjCfg) (st : DRState) : DRState :=
  { st with
    myIk := projTerm cfg st.myIk
    peerIk := projTerm cfg st.peerIk
    rk := projTerm cfg st.rk
    dhs := projTerm cfg st.dhs
    cks := projTerm cfg st.cks
    sid := projTerm cfg st.sid
    recv := st.recv.map (projRecvChain cfg) }

@[expose] noncomputable def projTRState (cfg : ProjCfg) (st : TRState) : TRState :=
  { toDRState := projDRState cfg st.toDRState
    spqr := projTerm cfg st.spqr }

@[expose] noncomputable def projHandshakeKeys (cfg : ProjCfg) (k : HandshakeKeys) :
    HandshakeKeys :=
  { rk := projTerm cfg k.rk, ck := projTerm cfg k.ck, pqr := projTerm cfg k.pqr }

@[expose] noncomputable def projSessionInfo (cfg : ProjCfg)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) : DY.Libsignal.TripleRatchet.SessionInfo :=
  { s with sid := projTerm cfg s.sid }

theorem projTerm_lit (cfg : ProjCfg) (s : String) :
    projTerm cfg (lit s) = lit s := projTerm_literalToBytes cfg _

theorem projTerm_litByte (cfg : ProjCfg) (b : UInt8) :
    projTerm cfg (litByte b) = litByte b := projTerm_literalToBytes cfg _

theorem projTerm_hmac (cfg : ProjCfg) (k m : DY.Bytes) :
    projTerm cfg (hmac k m) = hmac (projTerm cfg k) (projTerm cfg m) := projTerm_kdf cfg k m

theorem projTerm_hkdfBlock1 (cfg : ProjCfg) (prk info : DY.Bytes) :
    projTerm cfg (hkdfBlock1 prk info) = hkdfBlock1 (projTerm cfg prk) (projTerm cfg info) := by
  simp only [hkdfBlock1, projTerm_hmac, projTerm_concat, projTerm_litByte]

theorem projTerm_hkdfBlock2 (cfg : ProjCfg) (prk info : DY.Bytes) :
    projTerm cfg (hkdfBlock2 prk info) = hkdfBlock2 (projTerm cfg prk) (projTerm cfg info) := by
  simp only [hkdfBlock2, projTerm_hmac, projTerm_concat, projTerm_hkdfBlock1, projTerm_litByte]

theorem projTerm_hkdfBlock3 (cfg : ProjCfg) (prk info : DY.Bytes) :
    projTerm cfg (hkdfBlock3 prk info) = hkdfBlock3 (projTerm cfg prk) (projTerm cfg info) := by
  simp only [hkdfBlock3, projTerm_hmac, projTerm_concat, projTerm_hkdfBlock2, projTerm_litByte]

theorem projTerm_pqxdhIkm (cfg : ProjCfg) (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes)
    (ss : DY.Bytes) :
    projTerm cfg (pqxdhIkm dh1 dh2 dh3 dh4 ss) =
      pqxdhIkm (projTerm cfg dh1) (projTerm cfg dh2) (projTerm cfg dh3)
        (dh4.map (projTerm cfg)) (projTerm cfg ss) := by
  cases dh4 <;>
    simp [pqxdhIkm, DY.Libsignal.PQXDH.discontinuity, projTerm_concat, projTerm_literalToBytes]

theorem projTerm_pqxdhKdf (cfg : ProjCfg) (ikm : DY.Bytes) :
    projHandshakeKeys cfg (pqxdhKdf ikm) = pqxdhKdf (projTerm cfg ikm) := by
  simp [projHandshakeKeys, pqxdhKdf, DY.Libsignal.TripleRatchet.zeroSalt,
    DY.Libsignal.PQXDH.pqxdhLabel, projTerm_hmac, projTerm_hkdfBlock1, projTerm_hkdfBlock2,
    projTerm_hkdfBlock3, projTerm_lit, projTerm_literalToBytes]

theorem projTerm_kdfRk (cfg : ProjCfg) (rk dhOut : DY.Bytes) :
    (projTerm cfg (kdfRk rk dhOut).1, projTerm cfg (kdfRk rk dhOut).2) =
      kdfRk (projTerm cfg rk) (projTerm cfg dhOut) := by
  simp [kdfRk, projTerm_hmac, projTerm_hkdfBlock1, projTerm_hkdfBlock2, projTerm_lit]

theorem projTerm_createChain (cfg : ProjCfg) {rk theirPk ourSk : DY.Bytes}
    (hsk : ourSk ≠ randTerm cfg.baseA 32) :
    (projTerm cfg (createChain rk theirPk ourSk).1,
     projTerm cfg (createChain rk theirPk ourSk).2) =
      createChain (projTerm cfg rk) (projTerm cfg theirPk) (projTerm cfg ourSk) := by
  simp only [createChain, projTerm_kdfRk, projTerm_agree cfg hsk]

theorem projTerm_kdfCk (cfg : ProjCfg) (ck : DY.Bytes) :
    (projTerm cfg (kdfCk ck).1, projTerm cfg (kdfCk ck).2) = kdfCk (projTerm cfg ck) := by
  simp [kdfCk, projTerm_hmac, projTerm_litByte]

theorem projTerm_chainKeyAt (cfg : ProjCfg) (ck : DY.Bytes) :
    ∀ n, projTerm cfg (chainKeyAt ck n) = chainKeyAt (projTerm cfg ck) n
  | 0 => rfl
  | n + 1 => by
    simp only [chainKeyAt]
    rw [projTerm_chainKeyAt cfg _ n]
    have h1 := congrArg Prod.fst (projTerm_kdfCk cfg ck)
    dsimp only at h1; rw [h1]

theorem projTerm_trMsgKeys (cfg : ProjCfg) (pqSalt seed : DY.Bytes) :
    ({ cipherKey := projTerm cfg (trMsgKeys pqSalt seed).cipherKey
       macKey := projTerm cfg (trMsgKeys pqSalt seed).macKey
       iv := projTerm cfg (trMsgKeys pqSalt seed).iv } : MessageKeys) =
      trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed) := by
  simp [trMsgKeys, projTerm_hmac, projTerm_hkdfBlock1, projTerm_hkdfBlock2,
    projTerm_hkdfBlock3, projTerm_lit]

theorem projTerm_trHonestWireMsg (cfg : ProjCfg) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes) :
    projTerm cfg (trHonestWireMsg rk c pc ct pq) =
      trHonestWireMsg (projTerm cfg rk) c pc (projTerm cfg ct) (projTerm cfg pq) := by
  unfold trHonestWireMsg DY.TrWire.trWireMsg
  exact projTerm_trWire cfg _

theorem projTerm_consumeMessageKey (cfg : ProjCfg) (c : RecvChain) (counter : UInt32) :
    (consumeMessageKey c counter).map (fun r => (projTerm cfg r.1, projRecvChain cfg r.2)) =
      consumeMessageKey (projRecvChain cfg c) counter := by
  unfold consumeMessageKey
  simp only [projRecvChain]
  by_cases h1 : counter < c.index
  · simp only [h1, ↓reduceIte, Option.map_none]
  · by_cases h2 : counter.toNat - c.index.toNat > DY.Libsignal.TripleRatchet.maxForwardJumps
    · simp only [h1, h2, ↓reduceIte, Option.map_none]
    · by_cases h3 : counter = DY.Libsignal.TripleRatchet.u32Max
      · simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte, Option.map_none]
      · simp only [h1, h2, h3, ↓reduceIte, Option.map_some, Option.some.injEq, Prod.mk.injEq]
        have hck := projTerm_kdfCk cfg (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))
        rw [projTerm_chainKeyAt] at hck
        exact ⟨congrArg Prod.snd hck, by congr 1; exact congrArg Prod.fst hck⟩

theorem projTerm_recvHalfStep (cfg : ProjCfg) {st : DRState} {theirPk : DY.Bytes}
    (hdhs : st.dhs ≠ randTerm cfg.baseA 32) :
    (recvHalfStep st theirPk).map (fun r => (projTerm cfg r.1, projRecvChain cfg r.2)) =
      recvHalfStep (projDRState cfg st) (projTerm cfg theirPk) := by
  unfold recvHalfStep
  simp only [projDRState, projTerm_x25519LowOrder]
  split
  · rfl
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, projRecvChain]
    have hcc := projTerm_createChain cfg (rk := st.rk) (theirPk := theirPk) hdhs
    exact ⟨congrArg Prod.fst hcc, by congr 1; exact congrArg Prod.snd hcc⟩

theorem projTerm_skippedSeeds (cfg : ProjCfg) (c : RecvChain) (counter : UInt32) :
    (skippedSeeds c counter).map (projTerm cfg) =
      skippedSeeds (projRecvChain cfg c) counter := by
  unfold skippedSeeds
  simp only [List.map_map, projRecvChain]
  apply List.map_congr_left
  intro j _
  dsimp only [Function.comp]
  have hck := projTerm_kdfCk cfg (chainKeyAt c.chainKey j)
  rw [projTerm_chainKeyAt] at hck
  exact congrArg Prod.snd hck

theorem projTerm_findRecvChain (cfg : ProjCfg) (hM : 1 ≤ cfg.M)
    {recv : List RecvChain} {theirPk : DY.Bytes}
    (hrecv : ∀ c ∈ recv, SafeTerm cfg c.ratchetKey ∧ termDepth c.ratchetKey ≤ cfg.M)
    (hpk : SafeTerm cfg theirPk ∧ termDepth theirPk ≤ cfg.M) :
    (findRecvChain recv theirPk).map (projRecvChain cfg) =
      findRecvChain (recv.map (projRecvChain cfg)) (projTerm cfg theirPk) := by
  induction recv with
  | nil => rfl
  | cons c cs ih =>
    have hc := hrecv c (by simp)
    have hcs : ∀ c' ∈ cs, SafeTerm cfg c'.ratchetKey ∧ termDepth c'.ratchetKey ≤ cfg.M :=
      fun c' hc' => hrecv c' (by simp [hc'])
    simp only [findRecvChain, List.map_cons, List.find?_cons, projRecvChain]
    by_cases heq : c.ratchetKey = theirPk
    · simp [heq, projRecvChain]
    · have hne : projTerm cfg c.ratchetKey ≠ projTerm cfg theirPk :=
        fun h => heq (projTerm_inj cfg hM hc.1 hc.2 hpk.1 hpk.2 h)
      simp only [beq_eq_false_iff_ne.mpr heq, beq_eq_false_iff_ne.mpr hne]
      exact ih hcs

theorem projTerm_setRecvChain (cfg : ProjCfg) (hM : 1 ≤ cfg.M)
    {recv : List RecvChain} {c : RecvChain}
    (hrecv : ∀ c' ∈ recv, SafeTerm cfg c'.ratchetKey ∧ termDepth c'.ratchetKey ≤ cfg.M)
    (hc : SafeTerm cfg c.ratchetKey ∧ termDepth c.ratchetKey ≤ cfg.M) :
    (setRecvChain recv c).map (projRecvChain cfg) =
      setRecvChain (recv.map (projRecvChain cfg)) (projRecvChain cfg c) := by
  induction recv with
  | nil => rfl
  | cons c' cs ih =>
    have hc' := hrecv c' (by simp)
    have hcs : ∀ x ∈ cs, SafeTerm cfg x.ratchetKey ∧ termDepth x.ratchetKey ≤ cfg.M :=
      fun x hx => hrecv x (by simp [hx])
    simp only [setRecvChain, List.map_cons, projRecvChain]
    by_cases heq : c'.ratchetKey = c.ratchetKey
    · simp only [beq_iff_eq.mpr heq, beq_iff_eq.mpr (congrArg (projTerm cfg) heq), ↓reduceIte]
      congr 1; exact ih hcs
    · have hne : projTerm cfg c'.ratchetKey ≠ projTerm cfg c.ratchetKey :=
        fun h => heq (projTerm_inj cfg hM hc'.1 hc'.2 hc.1 hc.2 h)
      simp only [beq_eq_false_iff_ne.mpr heq, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      congr 1; exact ih hcs

theorem projTerm_pushRecvChain (cfg : ProjCfg) (recv : List RecvChain) (c : RecvChain) :
    (pushRecvChain recv c).map (projRecvChain cfg) =
      pushRecvChain (recv.map (projRecvChain cfg)) (projRecvChain cfg c) := by
  simp [pushRecvChain, List.map_drop, List.map_append]

theorem projTerm_initAliceState (cfg : ProjCfg) (peer : DY.Participant)
    {myIk peerIk dhsA theirSpk rk ck pqr : DY.Bytes}
    (hdhsA : dhsA ≠ randTerm cfg.baseA 32) :
    projTRState cfg (initAliceState peer myIk peerIk dhsA theirSpk rk ck pqr) =
      initAliceState peer (projTerm cfg myIk) (projTerm cfg peerIk) (projTerm cfg dhsA)
        (projTerm cfg theirSpk) (projTerm cfg rk) (projTerm cfg ck) (projTerm cfg pqr) := by
  unfold projTRState projDRState initAliceState
  have hcc := projTerm_createChain cfg (rk := rk) (theirPk := theirSpk) hdhsA
  dsimp only
  congr 1
  · congr 1
    · exact congrArg Prod.fst hcc
    · exact congrArg Prod.snd hcc
    · rw [projTerm_concat, projTerm_dhPk]; simp only [hdhsA, ↓reduceIte]
  · unfold DY.Spqr.spqrInit spqrA2B DY.Spqr.encodeSpqrDirectionParams
    rw [projTerm_spqrInit, projTerm_literalToBytes]

theorem projTerm_initBobState (cfg : ProjCfg) (peer : DY.Participant)
    (myIk peerIk spkSk ratchetKey rk ck pqr : DY.Bytes) :
    projTRState cfg (initBobState peer myIk peerIk spkSk ratchetKey rk ck pqr) =
      initBobState peer (projTerm cfg myIk) (projTerm cfg peerIk) (projTerm cfg spkSk)
        (projTerm cfg ratchetKey) (projTerm cfg rk) (projTerm cfg ck) (projTerm cfg pqr) := by
  unfold projTRState projDRState initBobState
  dsimp only
  congr 1
  · congr 1
    rw [projTerm_concat, projTerm_normalizeX25519Key]
  · unfold DY.Spqr.spqrInit spqrB2A DY.Spqr.encodeSpqrDirectionParams
    rw [projTerm_spqrInit, projTerm_literalToBytes]

/-! ### `SafeTerm` and `FillAllowed` Preservation on Protocol Key Schedule -/

theorem safeTerm_lit (cfg : ProjCfg) (s : String) : SafeTerm cfg (lit s) :=
  safeTerm_literalToBytes cfg _

theorem safeTerm_litByte (cfg : ProjCfg) (b : UInt8) : SafeTerm cfg (litByte b) :=
  safeTerm_literalToBytes cfg _

theorem safeTerm_hmac (cfg : ProjCfg) {k m : DY.Bytes} (hk : SafeTerm cfg k) (hm : SafeTerm cfg m) :
    SafeTerm cfg (hmac k m) := by
  unfold hmac; rw [safeTerm_kdf]; exact ⟨hk, hm⟩

theorem safeTerm_hkdfBlock1 (cfg : ProjCfg) {prk info : DY.Bytes}
    (hp : SafeTerm cfg prk) (hi : SafeTerm cfg info) :
    SafeTerm cfg (hkdfBlock1 prk info) :=
  safeTerm_hmac cfg hp (by rw [safeTerm_concat]; exact ⟨hi, safeTerm_litByte cfg 1⟩)

theorem safeTerm_hkdfBlock2 (cfg : ProjCfg) {prk info : DY.Bytes}
    (hp : SafeTerm cfg prk) (hi : SafeTerm cfg info) :
    SafeTerm cfg (hkdfBlock2 prk info) :=
  safeTerm_hmac cfg hp (by
    rw [safeTerm_concat]; exact ⟨safeTerm_hkdfBlock1 cfg hp hi,
      by rw [safeTerm_concat]; exact ⟨hi, safeTerm_litByte cfg 2⟩⟩)

theorem safeTerm_hkdfBlock3 (cfg : ProjCfg) {prk info : DY.Bytes}
    (hp : SafeTerm cfg prk) (hi : SafeTerm cfg info) :
    SafeTerm cfg (hkdfBlock3 prk info) :=
  safeTerm_hmac cfg hp (by
    rw [safeTerm_concat]; exact ⟨safeTerm_hkdfBlock2 cfg hp hi,
      by rw [safeTerm_concat]; exact ⟨hi, safeTerm_litByte cfg 3⟩⟩)

theorem safeTerm_kdfRk (cfg : ProjCfg) {rk dhOut : DY.Bytes}
    (hrk : SafeTerm cfg rk) (hdh : SafeTerm cfg dhOut) :
    SafeTerm cfg (kdfRk rk dhOut).1 ∧ SafeTerm cfg (kdfRk rk dhOut).2 :=
  ⟨safeTerm_hkdfBlock1 cfg (safeTerm_hmac cfg hrk hdh) (safeTerm_lit cfg _),
   safeTerm_hkdfBlock2 cfg (safeTerm_hmac cfg hrk hdh) (safeTerm_lit cfg _)⟩

theorem safeTerm_createChain (cfg : ProjCfg) {rk theirPk ourSk : DY.Bytes}
    (hrk : SafeTerm cfg rk) (hpk : SafeTerm cfg theirPk) (hsk : SafeTerm cfg ourSk) :
    SafeTerm cfg (createChain rk theirPk ourSk).1 ∧
    SafeTerm cfg (createChain rk theirPk ourSk).2 :=
  safeTerm_kdfRk cfg hrk (safeTerm_agree cfg hpk hsk)

theorem safeTerm_kdfCk (cfg : ProjCfg) {ck : DY.Bytes} (hck : SafeTerm cfg ck) :
    SafeTerm cfg (kdfCk ck).1 ∧ SafeTerm cfg (kdfCk ck).2 :=
  ⟨safeTerm_hmac cfg hck (safeTerm_litByte cfg 0x02),
   safeTerm_hmac cfg hck (safeTerm_litByte cfg 0x01)⟩

theorem safeTerm_chainKeyAt (cfg : ProjCfg) {ck : DY.Bytes} (hck : SafeTerm cfg ck) :
    ∀ n, SafeTerm cfg (chainKeyAt ck n)
  | 0 => hck
  | n + 1 => safeTerm_chainKeyAt cfg (safeTerm_kdfCk cfg hck).1 n

theorem safeTerm_trMsgKeys (cfg : ProjCfg) {pqSalt seed : DY.Bytes}
    (hp : SafeTerm cfg pqSalt) (hs : SafeTerm cfg seed) :
    SafeTerm cfg (trMsgKeys pqSalt seed).cipherKey ∧
    SafeTerm cfg (trMsgKeys pqSalt seed).macKey ∧
    SafeTerm cfg (trMsgKeys pqSalt seed).iv :=
  ⟨safeTerm_hkdfBlock1 cfg (safeTerm_hmac cfg hp hs) (safeTerm_lit cfg _),
   safeTerm_hkdfBlock2 cfg (safeTerm_hmac cfg hp hs) (safeTerm_lit cfg _),
   safeTerm_hkdfBlock3 cfg (safeTerm_hmac cfg hp hs) (safeTerm_lit cfg _)⟩

theorem safeTerm_computeMac (cfg : ProjCfg) {mk sIk rIk w : DY.Bytes}
    (h1 : SafeTerm cfg mk) (h2 : SafeTerm cfg sIk) (h3 : SafeTerm cfg rIk) (h4 : SafeTerm cfg w) :
    SafeTerm cfg (computeMac mk sIk rIk w) := by
  unfold computeMac
  rw [safeTerm_trunc]
  exact safeTerm_hmac cfg h1 (by rw [safeTerm_concat]; exact ⟨h2, by rw [safeTerm_concat]; exact ⟨h3, h4⟩⟩)

theorem safeTerm_pqxdhIkm (cfg : ProjCfg) {dh1 dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes}
    (h1 : SafeTerm cfg dh1) (h2 : SafeTerm cfg dh2) (h3 : SafeTerm cfg dh3)
    (h4 : ∀ d, dh4 = some d → SafeTerm cfg d) (hss : SafeTerm cfg ss) :
    SafeTerm cfg (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  unfold pqxdhIkm DY.Libsignal.PQXDH.discontinuity
  cases dh4 with
  | none =>
    simp only [safeTerm_concat]
    exact ⟨safeTerm_literalToBytes cfg _, h1, h2, h3, hss⟩
  | some d =>
    simp only [safeTerm_concat]
    exact ⟨safeTerm_literalToBytes cfg _, h1, h2, h3, h4 d rfl, hss⟩

theorem safeTerm_pqxdhKdf (cfg : ProjCfg) {ikm : DY.Bytes} (hikm : SafeTerm cfg ikm) :
    SafeTerm cfg (pqxdhKdf ikm).rk ∧ SafeTerm cfg (pqxdhKdf ikm).ck ∧ SafeTerm cfg (pqxdhKdf ikm).pqr := by
  have hz : SafeTerm cfg DY.Libsignal.TripleRatchet.zeroSalt := safeTerm_literalToBytes cfg _
  have hprk := safeTerm_hmac cfg hz hikm
  exact ⟨safeTerm_hkdfBlock1 cfg hprk (safeTerm_lit cfg _),
         safeTerm_hkdfBlock2 cfg hprk (safeTerm_lit cfg _),
         safeTerm_hkdfBlock3 cfg hprk (safeTerm_lit cfg _)⟩

theorem fillAllowed_mono (cfg : ProjCfg) {af₁ af₂ : DY.Bytes → Prop}
    (himp : ∀ u, af₁ u → af₂ u) (t : DY.Bytes) :
    FillAllowed cfg af₁ t → FillAllowed cfg af₂ t := by
  refine composedBytes_ind (P := fun t => FillAllowed cfg af₁ t → FillAllowed cfg af₂ t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x h; rw [fillAllowed_rand]; trivial
  · intro x h; rw [fillAllowed_lit]; trivial
  · intro x h1 h2 h
    change FillAllowed cfg af₁ (DY.Concat.concat x.lhs x.rhs) at h
    change FillAllowed cfg af₂ (DY.Concat.concat x.lhs x.rhs)
    rw [fillAllowed_concat] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h
    change FillAllowed cfg af₁ (DY.DiffieHellman.dhPk x.sk) at h
    change FillAllowed cfg af₂ (DY.DiffieHellman.dhPk x.sk)
    rw [fillAllowed_dhPk] at h ⊢; exact h1 h
  · intro x h1 h2 h; rw [fillAllowed_dh_pack] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h
    change FillAllowed cfg af₁ (DY.KdfExtract.kdfExtract x.salt x.ikm) at h
    change FillAllowed cfg af₂ (DY.KdfExtract.kdfExtract x.salt x.ikm)
    rw [fillAllowed_kdf] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h3 h
    change FillAllowed cfg af₁ (DY.SymEnc.symEnc x.key x.iv x.msg) at h
    change FillAllowed cfg af₂ (DY.SymEnc.symEnc x.key x.iv x.msg)
    rw [fillAllowed_sym] at h ⊢; exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
  · intro x h1 h
    change FillAllowed cfg af₁ (DY.Trunc.trunc8 x.input) at h
    change FillAllowed cfg af₂ (DY.Trunc.trunc8 x.input)
    rw [fillAllowed_trunc] at h ⊢; exact h1 h
  · intro x h1 h; rw [fillAllowed_var] at h ⊢; exact h1 h
  · intro x h1 h
    change FillAllowed cfg af₁ (DY.PQKem.kemPk x.sk) at h
    change FillAllowed cfg af₂ (DY.PQKem.kemPk x.sk)
    rw [fillAllowed_kemPk] at h ⊢; exact ⟨fun hf => himp _ (h.1 hf), h1 h.2⟩
  · intro x h1 h2 h; rw [fillAllowed_kemEncap] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h; rw [fillAllowed_kemSS] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h; rw [fillAllowed_kemRej] at h ⊢
    exact ⟨fun hf => himp _ (h.1 hf), h1 h.2.1, h2 h.2.2⟩
  · intro x h1 h
    change FillAllowed cfg af₁ (DY.Signature.vk x.sk) at h
    change FillAllowed cfg af₂ (DY.Signature.vk x.sk)
    rw [fillAllowed_vk] at h ⊢; exact h1 h
  · intro x h1 h2 h3 h; rw [fillAllowed_sign] at h ⊢
    exact ⟨fun hf => himp _ (h.1 hf), h1 h.2.1, h2 h.2.2.1, h3 h.2.2.2⟩
  · intro x h1 h2 h; rw [fillAllowed_spqrInit] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h; rw [fillAllowed_spqrSendSt] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h; rw [fillAllowed_spqrSendKey] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h; rw [fillAllowed_spqrSendMsg] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h; rw [fillAllowed_spqrRecvSt] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h; rw [fillAllowed_spqrRecvKey] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h3 h; rw [fillAllowed_spqrChainKey] at h ⊢; exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
  · intro x h1 h2 h3 h; rw [fillAllowed_trWire] at h ⊢; exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩

theorem fillAllowed_dh (cfg : ProjCfg) (af : DY.Bytes → Prop) {a b : DY.Bytes}
    (ha : FillAllowed cfg af a) (hb : FillAllowed cfg af b) :
    FillAllowed cfg af (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [fillAllowed_dh_pack]; exact ⟨ha, hb⟩
  | some x =>
    have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
    rw [hv] at hp; rw [← hp] at ha
    change FillAllowed cfg af (DY.DiffieHellman.dhPk x.sk) at ha
    rw [fillAllowed_dhPk] at ha
    dsimp only; split
    · rw [fillAllowed_dh_pack]; dsimp only
      exact ⟨by change FillAllowed cfg af (DY.DiffieHellman.dhPk x.sk); rw [fillAllowed_dhPk]; exact ha, hb⟩
    · rw [fillAllowed_dh_pack]; dsimp only
      exact ⟨by change FillAllowed cfg af (DY.DiffieHellman.dhPk b); rw [fillAllowed_dhPk]; exact hb, ha⟩

theorem fillAllowed_normalizeX25519Key (cfg : ProjCfg) (af : DY.Bytes → Prop) {t : DY.Bytes}
    (ht : FillAllowed cfg af t) :
    FillAllowed cfg af (DY.X25519.normalizeX25519Key t) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : t.view? DY.X25519.Variant.SubF with
  | none => exact ht
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
    rw [hv] at hp; rw [← hp, fillAllowed_var] at ht; exact ht

theorem fillAllowed_x25519TorsionVariant (cfg : ProjCfg) (af : DY.Bytes → Prop) {t : DY.Bytes}
    (v : Fin 4) (tor : Fin 8) (ht : FillAllowed cfg af t) :
    FillAllowed cfg af (DY.X25519.x25519TorsionVariant t v tor) := by
  unfold DY.X25519.x25519TorsionVariant
  split
  · exact fillAllowed_normalizeX25519Key cfg af ht
  · rw [fillAllowed_var]; exact fillAllowed_normalizeX25519Key cfg af ht

theorem fillAllowed_agree (cfg : ProjCfg) (af : DY.Bytes → Prop) {a b : DY.Bytes}
    (ha : FillAllowed cfg af a) (hb : FillAllowed cfg af b) :
    FillAllowed cfg af (DY.X25519.agree a b) :=
  fillAllowed_dh cfg af (fillAllowed_normalizeX25519Key cfg af ha) hb

theorem fillAllowed_spqrSend (cfg : ProjCfg) (af : DY.Bytes → Prop) {st coins : DY.Bytes}
    (hst : FillAllowed cfg af st) (hcoins : FillAllowed cfg af coins) :
    FillAllowed cfg af (DY.Spqr.spqrSend st coins).1 ∧
    FillAllowed cfg af (DY.Spqr.spqrSend st coins).2.1 ∧
    FillAllowed cfg af (DY.Spqr.spqrSend st coins).2.2 := by
  simp only [DY.Spqr.spqrSend]
  refine ⟨by rw [fillAllowed_spqrSendSt]; exact ⟨hst, hcoins⟩, ?_,
          by rw [fillAllowed_spqrSendMsg]; exact ⟨hst, hcoins⟩⟩
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none => rw [fillAllowed_spqrSendKey]; exact ⟨hst, hcoins⟩
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp; rw [← hp, fillAllowed_spqrInit] at hst
    unfold DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrIndexTerm
    rw [fillAllowed_spqrChainKey]
    exact ⟨hst.1, hst.2, fillAllowed_literalToBytes cfg af _⟩

theorem fillAllowed_spqrRecv (cfg : ProjCfg) (af : DY.Bytes → Prop) {st msg : DY.Bytes}
    {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (hst : FillAllowed cfg af st) (hmsg : FillAllowed cfg af msg)
    (h : DY.Spqr.spqrRecv st msg idx = some r) :
    FillAllowed cfg af r.1 ∧ FillAllowed cfg af r.2 := by
  unfold DY.Spqr.spqrRecv at h
  split at h
  · cases h
  · cases hv : st.view? DY.Spqr.InitState.SubF with
    | none =>
      rw [hv] at h; injection h with hr; rw [← hr]
      exact ⟨by rw [fillAllowed_spqrRecvSt]; exact ⟨hst, hmsg⟩,
             by rw [fillAllowed_spqrRecvKey]; exact ⟨hst, hmsg⟩⟩
    | some x =>
      rw [hv] at h; dsimp only at h
      cases hd : DY.Spqr.spqrParamsDir? x.params with
      | none => rw [hd] at h; cases h
      | some dir =>
        rw [hd] at h; injection h with hr; rw [← hr]
        refine ⟨by rw [fillAllowed_spqrRecvSt]; exact ⟨hst, hmsg⟩, ?_⟩
        split
        · exact fillAllowed_literalToBytes cfg af _
        · have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
          rw [hv] at hp; rw [← hp, fillAllowed_spqrInit] at hst
          unfold DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrDirectionParams DY.Spqr.encodeSpqrIndexTerm
          rw [fillAllowed_spqrChainKey]
          exact ⟨hst.1, fillAllowed_literalToBytes cfg af _, fillAllowed_literalToBytes cfg af _⟩

theorem fillAllowed_hmac (cfg : ProjCfg) (af : DY.Bytes → Prop) {k m : DY.Bytes}
    (hk : FillAllowed cfg af k) (hm : FillAllowed cfg af m) :
    FillAllowed cfg af (hmac k m) := by
  unfold hmac; rw [fillAllowed_kdf]; exact ⟨hk, hm⟩

theorem fillAllowed_lit (cfg : ProjCfg) (af : DY.Bytes → Prop) (s : String) :
    FillAllowed cfg af (lit s) :=
  fillAllowed_literalToBytes cfg af _

theorem fillAllowed_litByte (cfg : ProjCfg) (af : DY.Bytes → Prop) (b : UInt8) :
    FillAllowed cfg af (litByte b) :=
  fillAllowed_literalToBytes cfg af _

theorem fillAllowed_hkdfBlock1 (cfg : ProjCfg) (af : DY.Bytes → Prop) {prk info : DY.Bytes}
    (hp : FillAllowed cfg af prk) (hi : FillAllowed cfg af info) :
    FillAllowed cfg af (hkdfBlock1 prk info) :=
  fillAllowed_hmac cfg af hp (by rw [fillAllowed_concat]; exact ⟨hi, fillAllowed_litByte cfg af 1⟩)

theorem fillAllowed_hkdfBlock2 (cfg : ProjCfg) (af : DY.Bytes → Prop) {prk info : DY.Bytes}
    (hp : FillAllowed cfg af prk) (hi : FillAllowed cfg af info) :
    FillAllowed cfg af (hkdfBlock2 prk info) :=
  fillAllowed_hmac cfg af hp (by
    rw [fillAllowed_concat]; exact ⟨fillAllowed_hkdfBlock1 cfg af hp hi,
      by rw [fillAllowed_concat]; exact ⟨hi, fillAllowed_litByte cfg af 2⟩⟩)

theorem fillAllowed_hkdfBlock3 (cfg : ProjCfg) (af : DY.Bytes → Prop) {prk info : DY.Bytes}
    (hp : FillAllowed cfg af prk) (hi : FillAllowed cfg af info) :
    FillAllowed cfg af (hkdfBlock3 prk info) :=
  fillAllowed_hmac cfg af hp (by
    rw [fillAllowed_concat]; exact ⟨fillAllowed_hkdfBlock2 cfg af hp hi,
      by rw [fillAllowed_concat]; exact ⟨hi, fillAllowed_litByte cfg af 3⟩⟩)

theorem fillAllowed_kdfRk (cfg : ProjCfg) (af : DY.Bytes → Prop) {rk dhOut : DY.Bytes}
    (hrk : FillAllowed cfg af rk) (hdh : FillAllowed cfg af dhOut) :
    FillAllowed cfg af (kdfRk rk dhOut).1 ∧ FillAllowed cfg af (kdfRk rk dhOut).2 :=
  ⟨fillAllowed_hkdfBlock1 cfg af (fillAllowed_hmac cfg af hrk hdh) (fillAllowed_lit cfg af _),
   fillAllowed_hkdfBlock2 cfg af (fillAllowed_hmac cfg af hrk hdh) (fillAllowed_lit cfg af _)⟩

theorem fillAllowed_createChain (cfg : ProjCfg) (af : DY.Bytes → Prop) {rk theirPk ourSk : DY.Bytes}
    (hrk : FillAllowed cfg af rk) (hpk : FillAllowed cfg af theirPk) (hsk : FillAllowed cfg af ourSk) :
    FillAllowed cfg af (createChain rk theirPk ourSk).1 ∧
    FillAllowed cfg af (createChain rk theirPk ourSk).2 :=
  fillAllowed_kdfRk cfg af hrk (fillAllowed_agree cfg af hpk hsk)

theorem fillAllowed_kdfCk (cfg : ProjCfg) (af : DY.Bytes → Prop) {ck : DY.Bytes}
    (hck : FillAllowed cfg af ck) :
    FillAllowed cfg af (kdfCk ck).1 ∧ FillAllowed cfg af (kdfCk ck).2 :=
  ⟨fillAllowed_hmac cfg af hck (fillAllowed_litByte cfg af 0x02),
   fillAllowed_hmac cfg af hck (fillAllowed_litByte cfg af 0x01)⟩

theorem fillAllowed_chainKeyAt (cfg : ProjCfg) (af : DY.Bytes → Prop) {ck : DY.Bytes}
    (hck : FillAllowed cfg af ck) :
    ∀ n, FillAllowed cfg af (chainKeyAt ck n)
  | 0 => hck
  | n + 1 => fillAllowed_chainKeyAt cfg af (fillAllowed_kdfCk cfg af hck).1 n

theorem fillAllowed_trMsgKeys (cfg : ProjCfg) (af : DY.Bytes → Prop) {pqSalt seed : DY.Bytes}
    (hp : FillAllowed cfg af pqSalt) (hs : FillAllowed cfg af seed) :
    FillAllowed cfg af (trMsgKeys pqSalt seed).cipherKey ∧
    FillAllowed cfg af (trMsgKeys pqSalt seed).macKey ∧
    FillAllowed cfg af (trMsgKeys pqSalt seed).iv :=
  ⟨fillAllowed_hkdfBlock1 cfg af (fillAllowed_hmac cfg af hp hs) (fillAllowed_lit cfg af _),
   fillAllowed_hkdfBlock2 cfg af (fillAllowed_hmac cfg af hp hs) (fillAllowed_lit cfg af _),
   fillAllowed_hkdfBlock3 cfg af (fillAllowed_hmac cfg af hp hs) (fillAllowed_lit cfg af _)⟩

theorem fillAllowed_computeMac (cfg : ProjCfg) (af : DY.Bytes → Prop) {mk sIk rIk w : DY.Bytes}
    (h1 : FillAllowed cfg af mk) (h2 : FillAllowed cfg af sIk)
    (h3 : FillAllowed cfg af rIk) (h4 : FillAllowed cfg af w) :
    FillAllowed cfg af (computeMac mk sIk rIk w) := by
  unfold computeMac
  rw [fillAllowed_trunc]
  exact fillAllowed_hmac cfg af h1
    (by rw [fillAllowed_concat]; exact ⟨h2, by rw [fillAllowed_concat]; exact ⟨h3, h4⟩⟩)

theorem fillAllowed_pqxdhIkm (cfg : ProjCfg) (af : DY.Bytes → Prop)
    {dh1 dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes}
    (h1 : FillAllowed cfg af dh1) (h2 : FillAllowed cfg af dh2) (h3 : FillAllowed cfg af dh3)
    (h4 : ∀ d, dh4 = some d → FillAllowed cfg af d) (hss : FillAllowed cfg af ss) :
    FillAllowed cfg af (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  unfold pqxdhIkm DY.Libsignal.PQXDH.discontinuity
  cases dh4 with
  | none =>
    simp only [fillAllowed_concat]
    exact ⟨fillAllowed_literalToBytes cfg af _, h1, h2, h3, hss⟩
  | some d =>
    simp only [fillAllowed_concat]
    exact ⟨fillAllowed_literalToBytes cfg af _, h1, h2, h3, h4 d rfl, hss⟩

theorem fillAllowed_pqxdhKdf (cfg : ProjCfg) (af : DY.Bytes → Prop) {ikm : DY.Bytes}
    (hikm : FillAllowed cfg af ikm) :
    FillAllowed cfg af (pqxdhKdf ikm).rk ∧
    FillAllowed cfg af (pqxdhKdf ikm).ck ∧
    FillAllowed cfg af (pqxdhKdf ikm).pqr := by
  have hz : FillAllowed cfg af DY.Libsignal.TripleRatchet.zeroSalt :=
    fillAllowed_literalToBytes cfg af _
  have hprk := fillAllowed_hmac cfg af hz hikm
  exact ⟨fillAllowed_hkdfBlock1 cfg af hprk (fillAllowed_lit cfg af _),
         fillAllowed_hkdfBlock2 cfg af hprk (fillAllowed_lit cfg af _),
         fillAllowed_hkdfBlock3 cfg af hprk (fillAllowed_lit cfg af _)⟩

/-! ## 3. Modular 29-Rule Induction over `DY.Bytes.AttackerKnows` -/

theorem kemDecap_eq_some_iff {sk ct out : DY.Bytes} :
    (DY.PQKem.kemDecap sk ct : Option DY.Bytes) = some out ↔
      ∃ e, ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).1 ∧
        out = (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2 := by
  constructor
  · intro h
    simp only [DY.PQKem.kemDecap] at h
    cases hc : ct.view? DY.PQKem.Encap.SubF with
    | none => rw [hc] at h; cases h
    | some x =>
      rcases x with ⟨pk', e'⟩
      rw [hc] at h; dsimp only at h
      cases hp : pk'.view? DY.PQKem.Pk.SubF with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sk'⟩
        rw [hp] at h; dsimp only at h
        split at h
        · rename_i heq
          injection h with hout
          have hct := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct
          rw [hc] at hct; dsimp only at hct
          have hpk := DY.Bytes.pack_view? DY.PQKem.Pk.SubF pk'
          rw [hp] at hpk; dsimp only at hpk; rw [← heq] at hpk
          refine ⟨e', ?_, ?_⟩
          · rw [← hct, ← hpk]; rfl
          · rw [← hout, ← hpk]; rfl
        · cases h
  · rintro ⟨e, rfl, rfl⟩
    simp [DY.PQKem.kemDecap, DY.PQKem.kemEncap, DY.PQKem.kemPk, DY.BytesView.view_pack]

/-- Modular 29-rule least-fixpoint induction principle for `DY.Bytes.AttackerKnows` on the
12-theory composed term algebra. -/
theorem composed_attackerKnows_ind {tr : ExecTrace} {P : DY.Bytes → Prop}
    (hBase : ∀ b, tr.BaseAttackerKnows b → P b)
    (hLit : ∀ bs, P (DY.Literal.literalToBytes bs))
    (hConcat : ∀ l r, P l → P r → P (DY.Concat.concat l r))
    (hSplitL : ∀ l r, P (DY.Concat.concat l r) → P l)
    (hSplitR : ∀ l r, P (DY.Concat.concat l r) → P r)
    (hDhPk : ∀ sk, P sk → P (DY.DiffieHellman.dhPk sk))
    (hDh : ∀ pk sk, P pk → P sk → P (DY.DiffieHellman.dh pk sk))
    (hKdf : ∀ salt ikm, P salt → P ikm → P (DY.KdfExtract.kdfExtract salt ikm))
    (hSymEnc : ∀ k iv m, P k → P iv → P m → P (DY.SymEnc.symEnc k iv m))
    (hSymDec : ∀ k iv m, P k → P iv → P (DY.SymEnc.symEnc k iv m) → P m)
    (hTrunc : ∀ m, P m → P (DY.Trunc.trunc8 m))
    (hVar : ∀ k v t, P k → P (DY.X25519.x25519TorsionVariant k v t))
    (hNorm : ∀ x : DY.X25519.Variant.SubF DY.Bytes, P x.pack → P x.key)
    (hKemPk : ∀ sk, P sk → P (DY.PQKem.kemPk sk))
    (hKemEnc : ∀ pk e, P pk → P e → P (DY.PQKem.kemEncap pk e).1)
    (hKemSS : ∀ pk e, P pk → P e → P (DY.PQKem.kemEncap pk e).2)
    (hKemDec : ∀ sk e, P sk → P (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).1 →
      P (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2)
    (hKemRej : ∀ sk ct, P sk → P ct → P (DY.PQKem.kemRejKey sk ct))
    (hVk : ∀ sk, P sk → P (DY.Signature.vk sk))
    (hSign : ∀ sk nonce msg, P sk → P nonce → P msg → P (DY.Signature.sign sk nonce msg))
    (hSpqrInit : ∀ a p, P a → P p → P (DY.Spqr.spqrInit a p))
    (hSpqrCK : ∀ a p i, P a → P p → P i → P (DY.Spqr.spqrChainKey a p i))
    (hSpqrSS : ∀ st c, P st → P c → P (DY.Spqr.spqrSend st c).1)
    (hSpqrSK : ∀ st c, P st → P c → P (DY.Spqr.spqrSend st c).2.1)
    (hSpqrSM : ∀ st c, P st → P c → P (DY.Spqr.spqrSend st c).2.2)
    (hSpqrRS : ∀ st m i r, DY.Spqr.spqrRecv st m i = some r → P st → P m → P r.1)
    (hSpqrRK : ∀ st m i r, DY.Spqr.spqrRecv st m i = some r → P st → P m → P r.2)
    (hSpqrArgInit : ∀ x : DY.Spqr.InitState.SubF DY.Bytes, P x.pack → P x.authKey ∧ P x.params)
    (hSpqrArgSS : ∀ x : DY.Spqr.SendState.SubF DY.Bytes, P x.pack → P x.st ∧ P x.coins)
    (hSpqrArgRS : ∀ x : DY.Spqr.RecvState.SubF DY.Bytes, P x.pack → P x.st ∧ P x.msg)
    (hTrWire : ∀ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      P x.senderRatchetKey → P x.ciphertext → P x.pqRatchet → P x.pack)
    (hTrWireArg : ∀ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      P x.pack → P x.senderRatchetKey ∧ P x.ciphertext ∧ P x.pqRatchet)
    {b : DY.Bytes} (hk : b.AttackerKnows tr) : P b := by
  refine DY.Bytes.AttackerKnows.is_least_fixpoint P b tr ?_ (fun x hx => ?_) hk
  · apply DY.SubAttackerKnowledge.combine.implies
    rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hlt⟩
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Random.attackerKnowledge]
      intro x hx; rw [DY.Random.attKnowsRand_pred] at hx; exact hx.elim
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Literal.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | n, hlt'⟩
      · intro x hx; dsimp [DY.Literal.attackerKnowledge.internal] at hx
        rw [DY.Literal.literalToBytes.attackerKnowledge_pred] at hx
        rcases hx with ⟨bs, rfl⟩; exact hLit bs
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Concat.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | _ | n, hlt'⟩
      · intro x hx; dsimp [DY.Concat.attackerKnowledge.internal] at hx
        rw [DY.Concat.concat.attackerKnowledge_pred] at hx
        rcases hx with ⟨l, r, rfl, hl, hr⟩; exact hConcat l r hl hr
      · intro x hx; dsimp [DY.Concat.attackerKnowledge.internal] at hx
        rw [DY.Concat.splitLeft.attackerKnowledge_pred] at hx
        rcases hx with ⟨inp, r, i, hsp, hinp⟩
        exact hSplitL x r (DY.Concat.concat_split inp i x r hsp.symm ▸ hinp)
      · intro x hx; dsimp [DY.Concat.attackerKnowledge.internal] at hx
        rw [DY.Concat.splitRight.attackerKnowledge_pred] at hx
        rcases hx with ⟨inp, l, i, hsp, hinp⟩
        exact hSplitR l x (DY.Concat.concat_split inp i l x hsp.symm ▸ hinp)
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.DiffieHellman.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | n, hlt'⟩
      · intro x hx; dsimp [DY.DiffieHellman.attackerKnowledge.internal] at hx
        rw [DY.DiffieHellman.dhPk.attackerKnowledge_pred] at hx
        rcases hx with ⟨sk, rfl, hsk⟩; exact hDhPk sk hsk
      · intro x hx; dsimp [DY.DiffieHellman.attackerKnowledge.internal] at hx
        rw [DY.DiffieHellman.dh.attackerKnowledge_pred] at hx
        rcases hx with ⟨pk, sk, rfl, hpk, hsk⟩; exact hDh pk sk hpk hsk
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.KdfExtract.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | n, hlt'⟩
      · intro x hx; dsimp [DY.KdfExtract.attackerKnowledge.internal] at hx
        rw [DY.KdfExtract.kdfExtract.attackerKnowledge_pred] at hx
        rcases hx with ⟨s, i, rfl, hs, hi⟩; exact hKdf s i hs hi
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.SymEnc.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | n, hlt'⟩
      · rintro x ⟨k, iv, m, rfl, hk, hiv, hm⟩; exact hSymEnc k iv m hk hiv hm
      · rintro x ⟨k, iv, ct, hdec, hk, hiv, hct⟩
        have hct_eq := DY.SymEnc.symDec_eq_some k iv ct x hdec.symm
        exact hSymDec k iv x hk hiv (hct_eq ▸ hct)
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Trunc.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | n, hlt'⟩
      · rintro x ⟨m, rfl, hm⟩; exact hTrunc m hm
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.X25519.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | n, hlt'⟩
      · rintro x ⟨k, v, t, rfl, hk⟩; exact hVar k v t hk
      · rintro x ⟨y, hp, rfl⟩; exact hNorm y hp
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.PQKem.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | _ | _ | _ | n, hlt'⟩
      · rintro x ⟨sk, rfl, hsk⟩; exact hKemPk sk hsk
      · rintro x ⟨pk, e, rhs, heq, hpk, he⟩
        have h1 : x = (DY.PQKem.kemEncap pk e).1 := congrArg Prod.fst heq
        rw [h1]; exact hKemEnc pk e hpk he
      · rintro x ⟨pk, e, lhs, heq, hpk, he⟩
        have h2 : x = (DY.PQKem.kemEncap pk e).2 := congrArg Prod.snd heq
        rw [h2]; exact hKemSS pk e hpk he
      · rintro x ⟨sk, ct, hdec, hsk, hct⟩
        obtain ⟨e, rfl, rfl⟩ := kemDecap_eq_some_iff.mp hdec.symm
        exact hKemDec sk e hsk hct
      · rintro x ⟨sk, ct, rfl, hsk, hct⟩; exact hKemRej sk ct hsk hct
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Signature.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | n, hlt'⟩
      · intro x hx; dsimp [DY.Signature.attackerKnowledge.internal] at hx
        rw [DY.Signature.vk.attackerKnowledge_pred] at hx
        rcases hx with ⟨sk, rfl, hsk⟩; exact hVk sk hsk
      · intro x hx; dsimp [DY.Signature.attackerKnowledge.internal] at hx
        rw [DY.Signature.sign.attackerKnowledge_pred] at hx
        rcases hx with ⟨sk, nonce, msg, rfl, hsk, hn, hm⟩; exact hSign sk nonce msg hsk hn hm
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Spqr.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hlt'⟩
      · rintro x ⟨a, p, rfl, ha, hp⟩; exact hSpqrInit a p ha hp
      · rintro x ⟨a, p, i, rfl, ha, hp, hi⟩; exact hSpqrCK a p i ha hp hi
      · rintro x ⟨st, c, rfl, hst, hc⟩; exact hSpqrSS st c hst hc
      · rintro x ⟨st, c, rfl, hst, hc⟩; exact hSpqrSK st c hst hc
      · rintro x ⟨st, c, rfl, hst, hc⟩; exact hSpqrSM st c hst hc
      · rintro x ⟨st, m, i, r, hrecv, rfl, hst, hm⟩; exact hSpqrRS st m i r hrecv hst hm
      · rintro x ⟨st, m, i, r, hrecv, rfl, hst, hm⟩; exact hSpqrRK st m i r hrecv hst hm
      · rintro x (⟨y, hp, rfl | rfl⟩ | ⟨y, hp, rfl | rfl⟩ | ⟨y, hp, rfl | rfl⟩)
        · exact (hSpqrArgInit y hp).1
        · exact (hSpqrArgInit y hp).2
        · exact (hSpqrArgSS y hp).1
        · exact (hSpqrArgSS y hp).2
        · exact (hSpqrArgRS y hp).1
        · exact (hSpqrArgRS y hp).2
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.TrWire.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | n, hlt'⟩
      · rintro x ⟨y, rfl, h1, h2, h3⟩; exact hTrWire y h1 h2 h3
      · rintro x ⟨y, hp, hmem⟩
        obtain ⟨h1, h2, h3⟩ := hTrWireArg y hp
        rcases hmem with rfl | rfl | rfl <;> assumption
      · omega
    · omega
  · simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, DY.SubAttackerKnowledge.fromPred] at hx
    exact hBase x hx

/-! ## 4. Forward Attacker-Knowledge Preservation (`projTerm_attackerKnows_inv`) -/

/-- Recursive predicate ensuring `randTerm 5 32` (Bob's identity secret) cannot be extracted from
`t` via any sequence of Dolev-Yao destructors (`Concat`, `SymEnc.msg`, `Variant`,
`Spqr.{InitState, SendState, RecvState}`, `TrWireMsg`). -/
private def noIkBRand : DY.Bytes.PartialFunction DY.Random.Random Prop :=
  fun x _ => x.pack ≠ randTerm 5 32
private def noIkBTrue {F : Type → Type} [DY.SubBytesFunctor F] : DY.Bytes.PartialFunction F Prop := fun _ _ => True
private def noIkBConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Prop :=
  fun x rec => rec x.lhs ∧ rec x.rhs
private def noIkBSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Prop :=
  fun x rec => rec x.msg
private def noIkBVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Prop :=
  fun x rec => rec x.key
private def noIkBSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Prop :=
  fun x rec => rec x.authKey ∧ rec x.params
private def noIkBSpqrSS : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.coins
private def noIkBSpqrRS : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.msg
private def noIkBTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Prop :=
  fun x rec => rec x.senderRatchetKey ∧ rec x.ciphertext ∧ rec x.pqRatchet

private abbrev noIkBLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Prop | 0 => noIkBTrue
private abbrev noIkBConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Prop | 0 => noIkBConcat
private abbrev noIkBDhFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Prop | 0 => noIkBTrue | 1 => noIkBTrue
private abbrev noIkBKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Prop | 0 => noIkBTrue
private abbrev noIkBSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Prop | 0 => noIkBSym
private abbrev noIkBTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Prop | 0 => noIkBTrue
private abbrev noIkBVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Prop | 0 => noIkBVar
private abbrev noIkBKemFuns : (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Prop | 0 => noIkBTrue | 1 => noIkBTrue | 2 => noIkBTrue | 3 => noIkBTrue
private abbrev noIkBSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Prop | 0 => noIkBTrue | 1 => noIkBTrue
private abbrev noIkBSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Prop
  | 0 => noIkBSpqrInit | 1 => noIkBSpqrSS | 2 => noIkBTrue | 3 => noIkBTrue
  | 4 => noIkBSpqrRS | 5 => noIkBTrue | 6 => noIkBTrue
private abbrev noIkBTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Prop | 0 => noIkBTrWire

private abbrev noIkBAllFuns :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Prop
  | 0 => noIkBRand
  | 1 => DY.Bytes.PartialFunction.combine noIkBLitFuns
  | 2 => DY.Bytes.PartialFunction.combine noIkBConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine noIkBDhFuns
  | 4 => DY.Bytes.PartialFunction.combine noIkBKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine noIkBSymFuns
  | 6 => DY.Bytes.PartialFunction.combine noIkBTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine noIkBVarFuns
  | 8 => DY.Bytes.PartialFunction.combine noIkBKemFuns
  | 9 => DY.Bytes.PartialFunction.combine noIkBSigFuns
  | 10 => DY.Bytes.PartialFunction.combine noIkBSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine noIkBTrWireFuns

private abbrev noIkBFn : DY.Bytes.Function Prop := DY.Bytes.PartialFunction.combine noIkBAllFuns

/-- `randTerm 5 32` is not reachable from `t` via Dolev-Yao unwrap destructors. -/
def NoIkBInUnwrap (t : DY.Bytes) : Prop := t.rec noIkBFn

section NoIkBUnfold
unseal DY.Bytes

private theorem rec_eq_noIkBFn {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F Prop) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf noIkBFn := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [noIkBFn, noIkBAllFuns, noIkBLitFuns, noIkBConcatFuns, noIkBDhFuns,
        noIkBKdfFuns, noIkBSymFuns, noIkBTruncFuns, noIkBVarFuns, noIkBKemFuns, noIkBSigFuns,
        noIkBSpqrFuns, noIkBTrWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    NoIkBInUnwrap (DY.BytesView.pack x) = pf x (fun y _ => NoIkBInUnwrap y) := by
  unfold NoIkBInUnwrap
  rw [@DY.Bytes.rec_eq _ F _ _ Prop pf noIkBFn hsub x]

theorem noIkB_rand (x : DY.Random.Random DY.Bytes) : NoIkBInUnwrap x.pack ↔ x.pack ≠ randTerm 5 32 := by
  rw [rec_eq_noIkBFn noIkBRand]; rfl
theorem noIkB_lit (x : DY.Literal.Literal.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True := by
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_concat (l r : DY.Bytes) :
    NoIkBInUnwrap (DY.Concat.concat l r) ↔ NoIkBInUnwrap l ∧ NoIkBInUnwrap r := by
  change NoIkBInUnwrap ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_noIkBFn noIkBConcat]; rfl
theorem noIkB_dhPk (s : DY.Bytes) : NoIkBInUnwrap (DY.DiffieHellman.dhPk s) ↔ True := by
  change NoIkBInUnwrap ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_dh_pack (x : DY.DiffieHellman.Dh.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True := by
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_kdf (s i : DY.Bytes) : NoIkBInUnwrap (DY.KdfExtract.kdfExtract s i) ↔ True := by
  change NoIkBInUnwrap ({ salt := s, ikm := i } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_sym (k iv m : DY.Bytes) :
    NoIkBInUnwrap (DY.SymEnc.symEnc k iv m) ↔ NoIkBInUnwrap m := by
  change NoIkBInUnwrap ({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_noIkBFn noIkBSym]; rfl
theorem noIkB_trunc (a : DY.Bytes) : NoIkBInUnwrap (DY.Trunc.trunc8 a) ↔ True := by
  change NoIkBInUnwrap ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_var (x : DY.X25519.Variant.SubF DY.Bytes) :
    NoIkBInUnwrap x.pack ↔ NoIkBInUnwrap x.key := by
  rw [rec_eq_noIkBFn noIkBVar]; rfl
theorem noIkB_kemPk (s : DY.Bytes) : NoIkBInUnwrap (DY.PQKem.kemPk s) ↔ True := by
  change NoIkBInUnwrap ({ sk := s } : DY.PQKem.Pk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_kemEncap (x : DY.PQKem.Encap.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True := by
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_kemSS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True := by
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True := by
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_vk (s : DY.Bytes) : NoIkBInUnwrap (DY.Signature.vk s) ↔ True := by
  change NoIkBInUnwrap ({ sk := s } : DY.Signature.Vk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_sign (x : DY.Signature.Sign.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True := by
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_spqrInit (x : DY.Spqr.InitState.SubF DY.Bytes) :
    NoIkBInUnwrap x.pack ↔ NoIkBInUnwrap x.authKey ∧ NoIkBInUnwrap x.params := by
  rw [rec_eq_noIkBFn noIkBSpqrInit]; rfl
theorem noIkB_spqrSendSt (x : DY.Spqr.SendState.SubF DY.Bytes) :
    NoIkBInUnwrap x.pack ↔ NoIkBInUnwrap x.st ∧ NoIkBInUnwrap x.coins := by
  rw [rec_eq_noIkBFn noIkBSpqrSS]; rfl
theorem noIkB_spqrSendKey (x : DY.Spqr.SendKey.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True := by
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_spqrSendMsg (x : DY.Spqr.SendMsg.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True := by
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_spqrRecvSt (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    NoIkBInUnwrap x.pack ↔ NoIkBInUnwrap x.st ∧ NoIkBInUnwrap x.msg := by
  rw [rec_eq_noIkBFn noIkBSpqrRS]; rfl
theorem noIkB_spqrRecvKey (x : DY.Spqr.RecvKey.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True := by
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_spqrChainKey (x : DY.Spqr.ChainKey.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True := by
  rw [rec_eq_noIkBFn noIkBTrue]; rfl
theorem noIkB_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    NoIkBInUnwrap x.pack ↔
      NoIkBInUnwrap x.senderRatchetKey ∧ NoIkBInUnwrap x.ciphertext ∧ NoIkBInUnwrap x.pqRatchet := by
  rw [rec_eq_noIkBFn noIkBTrWire]; rfl

end NoIkBUnfold

theorem noIkB_ne_ikB {t : DY.Bytes} (h : NoIkBInUnwrap t) : t ≠ randTerm 5 32 := by
  intro heq; rw [heq] at h; exact (noIkB_rand ⟨5, 32⟩).mp h rfl

theorem noIkB_dh (a b : DY.Bytes) : NoIkBInUnwrap (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases a.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [noIkB_dh_pack]; trivial
  | some _ => dsimp only; split <;> (rw [noIkB_dh_pack]; trivial)

theorem noIkB_x25519TorsionVariant {t : DY.Bytes} (v : Fin 4) (tor : Fin 8) (h : NoIkBInUnwrap t) :
    NoIkBInUnwrap (DY.X25519.x25519TorsionVariant t v tor) := by
  have hn : NoIkBInUnwrap (DY.X25519.normalizeX25519Key t) := by
    unfold DY.X25519.normalizeX25519Key
    cases hv : t.view? DY.X25519.Variant.SubF with
    | none => exact h
    | some x =>
      have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
      rw [hv] at hp; rw [← hp, noIkB_var] at h; exact h
  unfold DY.X25519.x25519TorsionVariant
  split
  · exact hn
  · rw [noIkB_var]; exact hn

/-- Recursive predicate ensuring every unwrappable `Encap { pk := kemPk sk, entropy := e }` with
`isFillKemPk cfg sk` has both `projTerm cfg pk` and `projTerm cfg e` attacker-known on `tr0`. -/
private def ekTrue {F : Type → Type} [DY.SubBytesFunctor F] : DY.Bytes.PartialFunction F Prop := fun _ _ => True
private def ekConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF Prop :=
  fun x rec => rec x.lhs ∧ rec x.rhs
private def ekSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF Prop :=
  fun x rec => rec x.msg
private def ekVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF Prop :=
  fun x rec => rec x.key
private def ekKemEncap (cfg : ProjCfg) (tr0 : ExecTrace) :
    DY.Bytes.PartialFunction DY.PQKem.Encap.SubF Prop :=
  fun x _ => ∀ sk, x.pk = DY.PQKem.kemPk sk → isFillKemPk cfg sk →
    (projTerm cfg x.pk).AttackerKnows tr0 ∧ (projTerm cfg x.entropy).AttackerKnows tr0
private def ekSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF Prop :=
  fun x rec => rec x.authKey ∧ rec x.params
private def ekSpqrSS : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.coins
private def ekSpqrRS : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF Prop :=
  fun x rec => rec x.st ∧ rec x.msg
private def ekTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF Prop :=
  fun x rec => rec x.senderRatchetKey ∧ rec x.ciphertext ∧ rec x.pqRatchet

private abbrev ekLitFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) Prop | 0 => ekTrue
private abbrev ekConcatFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) Prop | 0 => ekConcat
private abbrev ekDhFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) Prop | 0 => ekTrue | 1 => ekTrue
private abbrev ekKdfFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) Prop | 0 => ekTrue
private abbrev ekSymFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) Prop | 0 => ekSym
private abbrev ekTruncFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) Prop | 0 => ekTrue
private abbrev ekVarFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) Prop | 0 => ekVar
private abbrev ekKemFuns (cfg : ProjCfg) (tr0 : ExecTrace) :
    (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) Prop
  | 0 => ekTrue | 1 => ekKemEncap cfg tr0 | 2 => ekTrue | 3 => ekTrue
private abbrev ekSigFuns : (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) Prop | 0 => ekTrue | 1 => ekTrue
private abbrev ekSpqrFuns : (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) Prop
  | 0 => ekSpqrInit | 1 => ekSpqrSS | 2 => ekTrue | 3 => ekTrue
  | 4 => ekSpqrRS | 5 => ekTrue | 6 => ekTrue
private abbrev ekTrWireFuns : (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) Prop | 0 => ekTrWire

private abbrev ekAllFuns (cfg : ProjCfg) (tr0 : ExecTrace) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) Prop
  | 0 => ekTrue
  | 1 => DY.Bytes.PartialFunction.combine ekLitFuns
  | 2 => DY.Bytes.PartialFunction.combine ekConcatFuns
  | 3 => DY.Bytes.PartialFunction.combine ekDhFuns
  | 4 => DY.Bytes.PartialFunction.combine ekKdfFuns
  | 5 => DY.Bytes.PartialFunction.combine ekSymFuns
  | 6 => DY.Bytes.PartialFunction.combine ekTruncFuns
  | 7 => DY.Bytes.PartialFunction.combine ekVarFuns
  | 8 => DY.Bytes.PartialFunction.combine (ekKemFuns cfg tr0)
  | 9 => DY.Bytes.PartialFunction.combine ekSigFuns
  | 10 => DY.Bytes.PartialFunction.combine ekSpqrFuns
  | 11 => DY.Bytes.PartialFunction.combine ekTrWireFuns

private abbrev ekFn (cfg : ProjCfg) (tr0 : ExecTrace) : DY.Bytes.Function Prop :=
  DY.Bytes.PartialFunction.combine (ekAllFuns cfg tr0)

/-- Every unwrappable `isFillKemPk` `Encap` subterm of `t` has attacker-known projected
`(pk, entropy)` on `tr0`. -/
def EncapKnown (cfg : ProjCfg) (tr0 : ExecTrace) (t : DY.Bytes) : Prop :=
  t.rec (ekFn cfg tr0)

section EncapKnownUnfold
unseal DY.Bytes

private theorem rec_eq_ekFn (cfg : ProjCfg) (tr0 : ExecTrace) {F : Type → Type}
    [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F Prop) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (ekFn cfg tr0) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [ekFn, ekAllFuns, ekLitFuns, ekConcatFuns, ekDhFuns, ekKdfFuns,
        ekSymFuns, ekTruncFuns, ekVarFuns, ekKemFuns, ekSigFuns, ekSpqrFuns, ekTrWireFuns,
        DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    EncapKnown cfg tr0 (DY.BytesView.pack x) = pf x (fun y _ => EncapKnown cfg tr0 y) := by
  unfold EncapKnown
  rw [@DY.Bytes.rec_eq _ F _ _ Prop pf (ekFn cfg tr0) hsub x]

theorem encapKnown_rand (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Random.Random DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True := by rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_lit (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Literal.Literal.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True := by rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_concat (cfg : ProjCfg) (tr0 : ExecTrace) (l r : DY.Bytes) :
    EncapKnown cfg tr0 (DY.Concat.concat l r) ↔ EncapKnown cfg tr0 l ∧ EncapKnown cfg tr0 r := by
  change EncapKnown cfg tr0 ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_ekFn cfg tr0 ekConcat]; rfl
theorem encapKnown_dhPk (cfg : ProjCfg) (tr0 : ExecTrace) (s : DY.Bytes) :
    EncapKnown cfg tr0 (DY.DiffieHellman.dhPk s) ↔ True := by
  change EncapKnown cfg tr0 ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_dh_pack (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True := by rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_kdf (cfg : ProjCfg) (tr0 : ExecTrace) (s i : DY.Bytes) :
    EncapKnown cfg tr0 (DY.KdfExtract.kdfExtract s i) ↔ True := by
  change EncapKnown cfg tr0 ({ salt := s, ikm := i } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_sym (cfg : ProjCfg) (tr0 : ExecTrace) (k iv m : DY.Bytes) :
    EncapKnown cfg tr0 (DY.SymEnc.symEnc k iv m) ↔ EncapKnown cfg tr0 m := by
  change EncapKnown cfg tr0 ({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_ekFn cfg tr0 ekSym]; rfl
theorem encapKnown_trunc (cfg : ProjCfg) (tr0 : ExecTrace) (a : DY.Bytes) :
    EncapKnown cfg tr0 (DY.Trunc.trunc8 a) ↔ True := by
  change EncapKnown cfg tr0 ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_var (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.X25519.Variant.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ EncapKnown cfg tr0 x.key := by
  rw [rec_eq_ekFn cfg tr0 ekVar]; rfl
theorem encapKnown_kemPk (cfg : ProjCfg) (tr0 : ExecTrace) (s : DY.Bytes) :
    EncapKnown cfg tr0 (DY.PQKem.kemPk s) ↔ True := by
  change EncapKnown cfg tr0 ({ sk := s } : DY.PQKem.Pk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_kemEncap (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.PQKem.Encap.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔
      ∀ sk, x.pk = DY.PQKem.kemPk sk → isFillKemPk cfg sk →
        (projTerm cfg x.pk).AttackerKnows tr0 ∧ (projTerm cfg x.entropy).AttackerKnows tr0 := by
  rw [rec_eq_ekFn cfg tr0 (ekKemEncap cfg tr0)]; rfl
theorem encapKnown_kemSS (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True := by rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_kemRej (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True := by rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_vk (cfg : ProjCfg) (tr0 : ExecTrace) (s : DY.Bytes) :
    EncapKnown cfg tr0 (DY.Signature.vk s) ↔ True := by
  change EncapKnown cfg tr0 ({ sk := s } : DY.Signature.Vk.SubF DY.Bytes).pack ↔ _
  rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_sign (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Signature.Sign.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True := by rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_spqrInit (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Spqr.InitState.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ EncapKnown cfg tr0 x.authKey ∧ EncapKnown cfg tr0 x.params := by
  rw [rec_eq_ekFn cfg tr0 ekSpqrInit]; rfl
theorem encapKnown_spqrSendSt (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Spqr.SendState.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ EncapKnown cfg tr0 x.st ∧ EncapKnown cfg tr0 x.coins := by
  rw [rec_eq_ekFn cfg tr0 ekSpqrSS]; rfl
theorem encapKnown_spqrSendKey (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True := by rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_spqrSendMsg (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True := by rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_spqrRecvSt (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ EncapKnown cfg tr0 x.st ∧ EncapKnown cfg tr0 x.msg := by
  rw [rec_eq_ekFn cfg tr0 ekSpqrRS]; rfl
theorem encapKnown_spqrRecvKey (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True := by rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_spqrChainKey (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True := by rw [rec_eq_ekFn cfg tr0 ekTrue]; rfl
theorem encapKnown_trWire (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔
      EncapKnown cfg tr0 x.senderRatchetKey ∧ EncapKnown cfg tr0 x.ciphertext ∧
        EncapKnown cfg tr0 x.pqRatchet := by
  rw [rec_eq_ekFn cfg tr0 ekTrWire]; rfl

end EncapKnownUnfold

theorem encapKnown_mono (cfg : ProjCfg) {tr0 tr0' : ExecTrace} (hle : tr0 ≤ tr0') (t : DY.Bytes) :
    EncapKnown cfg tr0 t → EncapKnown cfg tr0' t := by
  refine composedBytes_ind (P := fun t => EncapKnown cfg tr0 t → EncapKnown cfg tr0' t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x _; rw [encapKnown_rand]; trivial
  · intro x _; rw [encapKnown_lit]; trivial
  · intro x h1 h2 h
    change EncapKnown cfg tr0 (DY.Concat.concat x.lhs x.rhs) at h
    change EncapKnown cfg tr0' (DY.Concat.concat x.lhs x.rhs)
    rw [encapKnown_concat] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x _ _; change EncapKnown cfg tr0' (DY.DiffieHellman.dhPk x.sk); rw [encapKnown_dhPk]; trivial
  · intro x _ _ _; rw [encapKnown_dh_pack]; trivial
  · intro x _ _ _; change EncapKnown cfg tr0' (DY.KdfExtract.kdfExtract x.salt x.ikm); rw [encapKnown_kdf]; trivial
  · intro x _ _ h3 h
    change EncapKnown cfg tr0 (DY.SymEnc.symEnc x.key x.iv x.msg) at h
    change EncapKnown cfg tr0' (DY.SymEnc.symEnc x.key x.iv x.msg)
    rw [encapKnown_sym] at h ⊢; exact h3 h
  · intro x _ _; change EncapKnown cfg tr0' (DY.Trunc.trunc8 x.input); rw [encapKnown_trunc]; trivial
  · intro x h1 h; rw [encapKnown_var] at h ⊢; exact h1 h
  · intro x _ _; change EncapKnown cfg tr0' (DY.PQKem.kemPk x.sk); rw [encapKnown_kemPk]; trivial
  · intro x _ _ h; rw [encapKnown_kemEncap] at h ⊢
    intro sk hpk hf
    have ⟨hk1, hk2⟩ := h sk hpk hf
    exact ⟨DY.Bytes.AttackerKnows_le _ tr0 tr0' hle hk1, DY.Bytes.AttackerKnows_le _ tr0 tr0' hle hk2⟩
  · intro x _ _ _; rw [encapKnown_kemSS]; trivial
  · intro x _ _ _; rw [encapKnown_kemRej]; trivial
  · intro x _ _; change EncapKnown cfg tr0' (DY.Signature.vk x.sk); rw [encapKnown_vk]; trivial
  · intro x _ _ _ _; rw [encapKnown_sign]; trivial
  · intro x h1 h2 h; rw [encapKnown_spqrInit] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x h1 h2 h; rw [encapKnown_spqrSendSt] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x _ _ _; rw [encapKnown_spqrSendKey]; trivial
  · intro x _ _ _; rw [encapKnown_spqrSendMsg]; trivial
  · intro x h1 h2 h; rw [encapKnown_spqrRecvSt] at h ⊢; exact ⟨h1 h.1, h2 h.2⟩
  · intro x _ _ _; rw [encapKnown_spqrRecvKey]; trivial
  · intro x _ _ _ _; rw [encapKnown_spqrChainKey]; trivial
  · intro x h1 h2 h3 h; rw [encapKnown_trWire] at h ⊢; exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩

theorem encapKnown_dh (cfg : ProjCfg) (tr0 : ExecTrace) (a b : DY.Bytes) :
    EncapKnown cfg tr0 (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases a.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [encapKnown_dh_pack]; trivial
  | some _ => dsimp only; split <;> (rw [encapKnown_dh_pack]; trivial)

theorem encapKnown_x25519TorsionVariant (cfg : ProjCfg) (tr0 : ExecTrace) {t : DY.Bytes}
    (v : Fin 4) (tor : Fin 8) (h : EncapKnown cfg tr0 t) :
    EncapKnown cfg tr0 (DY.X25519.x25519TorsionVariant t v tor) := by
  have hn : EncapKnown cfg tr0 (DY.X25519.normalizeX25519Key t) := by
    unfold DY.X25519.normalizeX25519Key
    cases hv : t.view? DY.X25519.Variant.SubF with
    | none => exact h
    | some x =>
      have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
      rw [hv] at hp; rw [← hp, encapKnown_var] at h; exact h
  unfold DY.X25519.x25519TorsionVariant
  split
  · exact hn
  · rw [encapKnown_var]; exact hn

/-- Combined inductive invariant proved for every attacker-known term on `trN`. -/
@[expose] def ProjKnowsInv (cfg : ProjCfg) (trN tr0 : ExecTrace) (b : DY.Bytes) : Prop :=
  SafeTerm cfg b ∧
  NoIkBInUnwrap b ∧
  FillAllowed cfg (·.AttackerKnows trN) b ∧
  EncapKnown cfg tr0 b ∧
  (projTerm cfg b).AttackerKnows tr0

private theorem attackerKnows_literalToBytes (bs : ByteArray) (tr : ExecTrace) :
    (DY.Literal.literalToBytes bs : DY.Bytes).AttackerKnows tr := by
  refine DY.Bytes.AttackerKnows.prove DY.Literal.literalToBytes.attackerKnowledge _ tr ?_
  rw [DY.Literal.literalToBytes.attackerKnowledge_pred]
  exact ⟨bs, rfl⟩

/-- Forward attacker-knowledge preservation: if every base-known message of `trN` satisfies
`ProjKnowsInv cfg trN tr0`, then every `b.AttackerKnows trN` does as well. -/
theorem projTerm_attackerKnows_inv (cfg : ProjCfg) {trN tr0 : ExecTrace}
    (hBase : ∀ b, trN.BaseAttackerKnows b → ProjKnowsInv cfg trN tr0 b)
    {b : DY.Bytes} (hk : b.AttackerKnows trN) :
    ProjKnowsInv cfg trN tr0 b := by
  have hInv : ∀ b, b.AttackerKnows trN → b.AttackerKnows trN ∧ ProjKnowsInv cfg trN tr0 b := by
    intro b hkb
    refine composed_attackerKnows_ind
      (P := fun x => x.AttackerKnows trN ∧ ProjKnowsInv cfg trN tr0 x)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hkb
    · intro x hx
      exact ⟨DY.Bytes.AttackerKnows.prove_from_base x trN hx, hBase x hx⟩
    · intro bs
      refine ⟨attackerKnows_literalToBytes bs trN,
        safeTerm_literalToBytes cfg bs,
        by change NoIkBInUnwrap ({ lit := bs } : DY.Literal.Literal.SubF DY.Bytes).pack; rw [noIkB_lit]; trivial,
        fillAllowed_literalToBytes cfg _ bs,
        by change EncapKnown cfg tr0 ({ lit := bs } : DY.Literal.Literal.SubF DY.Bytes).pack; rw [encapKnown_lit]; trivial, ?_⟩
      rw [projTerm_literalToBytes]
      exact attackerKnows_literalToBytes bs tr0
    · intro l r ⟨hkl, h1⟩ ⟨hkr, h2⟩
      refine ⟨DY.Concat.attacker_knows_concat l r trN hkl hkr,
        by rw [safeTerm_concat]; exact ⟨h1.1, h2.1⟩,
        by rw [noIkB_concat]; exact ⟨h1.2.1, h2.2.1⟩,
        by rw [fillAllowed_concat]; exact ⟨h1.2.2.1, h2.2.2.1⟩,
        by rw [encapKnown_concat]; exact ⟨h1.2.2.2.1, h2.2.2.2.1⟩, ?_⟩
      rw [projTerm_concat]
      exact DY.Concat.attacker_knows_concat _ _ tr0 h1.2.2.2.2 h2.2.2.2.2
    · intro l r ⟨hkc, h⟩
      have hsp := DY.Concat.attacker_knows_split (DY.Concat.concat l r) l.length trN hkc
      rw [DY.Concat.split_concat] at hsp
      have hsp0 := DY.Concat.attacker_knows_split
        (DY.Concat.concat (projTerm cfg l) (projTerm cfg r)) (projTerm cfg l).length tr0
        (by rw [← projTerm_concat]; exact h.2.2.2.2)
      rw [DY.Concat.split_concat] at hsp0
      exact ⟨hsp.1, ((safeTerm_concat cfg l r).mp h.1).1, (noIkB_concat l r).mp h.2.1 |>.1,
        (fillAllowed_concat cfg _ l r).mp h.2.2.1 |>.1,
        (encapKnown_concat cfg tr0 l r).mp h.2.2.2.1 |>.1, hsp0.1⟩
    · intro l r ⟨hkc, h⟩
      have hsp := DY.Concat.attacker_knows_split (DY.Concat.concat l r) l.length trN hkc
      rw [DY.Concat.split_concat] at hsp
      have hsp0 := DY.Concat.attacker_knows_split
        (DY.Concat.concat (projTerm cfg l) (projTerm cfg r)) (projTerm cfg l).length tr0
        (by rw [← projTerm_concat]; exact h.2.2.2.2)
      rw [DY.Concat.split_concat] at hsp0
      exact ⟨hsp.2, ((safeTerm_concat cfg l r).mp h.1).2, (noIkB_concat l r).mp h.2.1 |>.2,
        (fillAllowed_concat cfg _ l r).mp h.2.2.1 |>.2,
        (encapKnown_concat cfg tr0 l r).mp h.2.2.2.1 |>.2, hsp0.2⟩
    · intro sk ⟨hksk, h⟩
      have hne : sk ≠ randTerm cfg.baseA 32 := by
        intro heq; have hs := h.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.1 rfl
      refine ⟨DY.DiffieHellman.attacker_knows_dhPk sk trN hksk,
        by rw [safeTerm_dhPk]; exact Or.inr h.1,
        by rw [noIkB_dhPk]; trivial,
        by rw [fillAllowed_dhPk]; exact h.2.2.1,
        by rw [encapKnown_dhPk]; trivial, ?_⟩
      rw [projTerm_dhPk]; simp only [hne, ↓reduceIte]
      exact DY.DiffieHellman.attacker_knows_dhPk _ tr0 h.2.2.2.2
    · intro pk sk ⟨hkpk, h1⟩ ⟨hksk, h2⟩
      have hne : sk ≠ randTerm cfg.baseA 32 := by
        intro heq; have hs := h2.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.1 rfl
      refine ⟨DY.DiffieHellman.attacker_knows_dh pk sk trN hkpk hksk,
        safeTerm_dh cfg h1.1 h2.1, noIkB_dh pk sk,
        fillAllowed_dh cfg _ h1.2.2.1 h2.2.2.1, encapKnown_dh cfg tr0 pk sk, ?_⟩
      rw [projTerm_dh cfg hne]
      exact DY.DiffieHellman.attacker_knows_dh _ _ tr0 h1.2.2.2.2 h2.2.2.2.2
    · intro s i ⟨hks, h1⟩ ⟨hki, h2⟩
      refine ⟨DY.KdfExtract.attacker_knows_kdfExtract s i trN hks hki,
        by rw [safeTerm_kdf]; exact ⟨h1.1, h2.1⟩,
        by rw [noIkB_kdf]; trivial,
        by rw [fillAllowed_kdf]; exact ⟨h1.2.2.1, h2.2.2.1⟩,
        by rw [encapKnown_kdf]; trivial, ?_⟩
      rw [projTerm_kdf]
      exact DY.KdfExtract.attacker_knows_kdfExtract _ _ tr0 h1.2.2.2.2 h2.2.2.2.2
    · intro k iv m ⟨hkk, h1⟩ ⟨hkiv, h2⟩ ⟨hkm, h3⟩
      refine ⟨DY.SymEnc.attacker_knows_symEnc k iv m trN hkk hkiv hkm,
        by rw [safeTerm_sym]; exact ⟨h1.1, h2.1, h3.1⟩,
        by rw [noIkB_sym]; exact h3.2.1,
        by rw [fillAllowed_sym]; exact ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
        by rw [encapKnown_sym]; exact h3.2.2.2.1, ?_⟩
      rw [projTerm_sym]
      exact DY.SymEnc.attacker_knows_symEnc _ _ _ tr0 h1.2.2.2.2 h2.2.2.2.2 h3.2.2.2.2
    · intro k iv m ⟨hkk, h1⟩ ⟨hkiv, h2⟩ ⟨hkct, h3⟩
      refine ⟨DY.SymEnc.attacker_knows_symDec k iv _ m trN hkk hkiv hkct (DY.SymEnc.symDec_symEnc _ _ _),
        ((safeTerm_sym cfg k iv m).mp h3.1).2.2,
        (noIkB_sym k iv m).mp h3.2.1,
        ((fillAllowed_sym cfg _ k iv m).mp h3.2.2.1).2.2,
        (encapKnown_sym cfg tr0 k iv m).mp h3.2.2.2.1, ?_⟩
      have hct0 : (DY.SymEnc.symEnc (projTerm cfg k) (projTerm cfg iv) (projTerm cfg m)).AttackerKnows tr0 := by
        rw [← projTerm_sym]; exact h3.2.2.2.2
      exact DY.SymEnc.attacker_knows_symDec _ _ _ _ tr0 h1.2.2.2.2 h2.2.2.2.2 hct0
        (DY.SymEnc.symDec_symEnc _ _ _)
    · intro m ⟨hkm, h⟩
      refine ⟨DY.Trunc.attacker_knows_trunc8 m trN hkm,
        by rw [safeTerm_trunc]; exact h.1,
        by rw [noIkB_trunc]; trivial,
        by rw [fillAllowed_trunc]; exact h.2.2.1,
        by rw [encapKnown_trunc]; trivial, ?_⟩
      rw [projTerm_trunc]
      exact DY.Trunc.attacker_knows_trunc8 _ tr0 h.2.2.2.2
    · intro k v t ⟨hkk, h⟩
      have hkn : (DY.X25519.x25519TorsionVariant k v t).AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ trN
          ⟨k, v, t, rfl, hkk⟩
      refine ⟨hkn, safeTerm_x25519TorsionVariant cfg v t h.1,
        noIkB_x25519TorsionVariant v t h.2.1,
        fillAllowed_x25519TorsionVariant cfg _ v t h.2.2.1,
        encapKnown_x25519TorsionVariant cfg tr0 v t h.2.2.2.1, ?_⟩
      rw [projTerm_x25519TorsionVariant]
      exact DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ tr0
        ⟨projTerm cfg k, v, t, rfl, h.2.2.2.2⟩
    · intro x ⟨hkx, h⟩
      have hkn : x.key.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ trN ⟨x, hkx, rfl⟩
      refine ⟨hkn, (safeTerm_var cfg x).mp h.1, (noIkB_var x).mp h.2.1,
        (fillAllowed_var cfg _ x).mp h.2.2.1, (encapKnown_var cfg tr0 x).mp h.2.2.2.1, ?_⟩
      have h0 : ({ key := projTerm cfg x.key, variation := x.variation, torsion := x.torsion } :
          DY.X25519.Variant.SubF DY.Bytes).pack.AttackerKnows tr0 := by
        rw [← projTerm_var]; exact h.2.2.2.2
      exact DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ tr0 ⟨_, h0, rfl⟩
    · intro sk ⟨hksk, h⟩
      have hneA : sk ≠ randTerm (cfg.baseA + 6) 64 := by
        intro heq; have hs := h.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.2.2.1 rfl
      have hne26 : ¬ (cfg.w.withOpk = true ∧ sk = randTerm 26 64) := by
        rintro ⟨hw, heq⟩; have hs := h.1; rw [heq, safeTerm_randTerm] at hs; exact (hs.2.2.2.2.2.2.2 hw).1 rfl
      have hkn : (DY.PQKem.kemPk sk).AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemPk.attackerKnowledge _ trN ⟨sk, rfl, hksk⟩
      refine ⟨hkn, by rw [safeTerm_kemPk]; exact Or.inr (Or.inr (Or.inr h.1)),
        by rw [noIkB_kemPk]; trivial,
        by rw [fillAllowed_kemPk]; exact ⟨fun _ => hkn, h.2.2.1⟩,
        by rw [encapKnown_kemPk]; trivial, ?_⟩
      rw [projTerm_kemPk]
      simp only [hneA, hne26, ↓reduceIte]
      split
      · exact tagTerm_attackerKnows tr0 cfg.M (fillPayload_attackerKnows tr0 _) _
      · exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemPk.attackerKnowledge _ tr0
          ⟨projTerm cfg sk, rfl, h.2.2.2.2⟩
    · intro pk e ⟨hkpk, h1⟩ ⟨hke, h2⟩
      have hkn : (DY.PQKem.kemEncap pk e).1.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapCipher.attackerKnowledge _ trN
          ⟨pk, e, (DY.PQKem.kemEncap pk e).2, rfl, hkpk, hke⟩
      refine ⟨hkn,
        by change SafeTerm cfg ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack; rw [safeTerm_kemEncap]; exact ⟨h1.1, h2.1⟩,
        by change NoIkBInUnwrap ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack; rw [noIkB_kemEncap]; trivial,
        by change FillAllowed cfg _ ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack; rw [fillAllowed_kemEncap]; exact ⟨h1.2.2.1, h2.2.2.1⟩,
        by change EncapKnown cfg tr0 ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack; rw [encapKnown_kemEncap]; exact fun _ _ _ => ⟨h1.2.2.2.2, h2.2.2.2.2⟩, ?_⟩
      change (projTerm cfg ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).AttackerKnows tr0
      rw [projTerm_kemEncap]
      exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapCipher.attackerKnowledge _ tr0
        ⟨projTerm cfg pk, projTerm cfg e, _, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro pk e ⟨hkpk, h1⟩ ⟨hke, h2⟩
      have hkn : (DY.PQKem.kemEncap pk e).2.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ trN
          ⟨pk, e, (DY.PQKem.kemEncap pk e).1, rfl, hkpk, hke⟩
      refine ⟨hkn,
        by change SafeTerm cfg ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack; rw [safeTerm_kemSS]; exact ⟨h1.1, h2.1⟩,
        by change NoIkBInUnwrap ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack; rw [noIkB_kemSS]; trivial,
        by change FillAllowed cfg _ ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack; rw [fillAllowed_kemSS]; exact ⟨h1.2.2.1, h2.2.2.1⟩,
        by change EncapKnown cfg tr0 ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack; rw [encapKnown_kemSS]; trivial, ?_⟩
      change (projTerm cfg ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).AttackerKnows tr0
      rw [projTerm_kemSS]
      exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ tr0
        ⟨projTerm cfg pk, projTerm cfg e, _, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro sk e ⟨hksk, h1⟩ ⟨hkct, h2⟩
      have hdec : some (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2 =
          DY.PQKem.kemDecap sk (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).1 :=
        (kemDecap_eq_some_iff.mpr ⟨e, rfl, rfl⟩).symm
      have hkn : (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemDecap.attackerKnowledge _ trN
          ⟨sk, _, hdec, hksk, hkct⟩
      have hs2 := (safeTerm_kemEncap cfg ⟨DY.PQKem.kemPk sk, e⟩).mp h2.1
      have hf2 := (fillAllowed_kemEncap cfg _ ⟨DY.PQKem.kemPk sk, e⟩).mp h2.2.2.1
      have hek2 := (encapKnown_kemEncap cfg tr0 ⟨DY.PQKem.kemPk sk, e⟩).mp h2.2.2.2.1
      refine ⟨hkn,
        by change SafeTerm cfg ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack; rw [safeTerm_kemSS]; exact hs2,
        by change NoIkBInUnwrap ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack; rw [noIkB_kemSS]; trivial,
        by change FillAllowed cfg _ ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack; rw [fillAllowed_kemSS]; exact hf2,
        by change EncapKnown cfg tr0 ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack; rw [encapKnown_kemSS]; trivial, ?_⟩
      change (projTerm cfg ({ pk := DY.PQKem.kemPk sk, entropy := e } :
        DY.PQKem.SharedSecret.SubF DY.Bytes).pack).AttackerKnows tr0
      rw [projTerm_kemSS]
      by_cases hfill : isFillKemPk cfg sk
      · obtain ⟨hpk0, he0⟩ := hek2 sk rfl hfill
        exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ tr0
          ⟨projTerm cfg (DY.PQKem.kemPk sk), projTerm cfg e, _, rfl, hpk0, he0⟩
      · have hneA : sk ≠ randTerm (cfg.baseA + 6) 64 := by
          intro heq; have hs := h1.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.2.2.1 rfl
        have hne26 : ¬ (cfg.w.withOpk = true ∧ sk = randTerm 26 64) := by
          rintro ⟨hw, heq⟩; have hs := h1.1; rw [heq, safeTerm_randTerm] at hs; exact (hs.2.2.2.2.2.2.2 hw).1 rfl
        have hpk_eq : projTerm cfg (DY.PQKem.kemPk sk) = DY.PQKem.kemPk (projTerm cfg sk) := by
          rw [projTerm_kemPk]; simp only [hneA, hne26, hfill, ↓reduceIte]
        have hct0 : (DY.PQKem.kemEncap (DY.PQKem.kemPk (projTerm cfg sk)) (projTerm cfg e)).1.AttackerKnows tr0 := by
          rw [← hpk_eq]
          have := h2.2.2.2.2
          change (projTerm cfg ({ pk := DY.PQKem.kemPk sk, entropy := e } :
            DY.PQKem.Encap.SubF DY.Bytes).pack).AttackerKnows tr0 at this
          rw [projTerm_kemEncap] at this
          exact this
        rw [hpk_eq]
        exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemDecap.attackerKnowledge _ tr0
          ⟨projTerm cfg sk, _, (kemDecap_eq_some_iff.mpr ⟨projTerm cfg e, rfl, rfl⟩).symm,
           h1.2.2.2.2, hct0⟩
    · intro sk ct ⟨hksk, h1⟩ ⟨hkct, h2⟩
      have hkn : (DY.PQKem.kemRejKey sk ct).AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ trN ⟨sk, ct, rfl, hksk, hkct⟩
      refine ⟨hkn,
        by change SafeTerm cfg ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack; rw [safeTerm_kemRej]; exact ⟨Or.inr h1.1, h2.1⟩,
        by change NoIkBInUnwrap ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack; rw [noIkB_kemRej]; trivial,
        by change FillAllowed cfg _ ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack; rw [fillAllowed_kemRej]; exact ⟨fun _ => hkn, h1.2.2.1, h2.2.2.1⟩,
        by change EncapKnown cfg tr0 ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack; rw [encapKnown_kemRej]; trivial, ?_⟩
      change (projTerm cfg ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).AttackerKnows tr0
      rw [projTerm_kemRej]
      split
      · exact tagTerm_attackerKnows tr0 cfg.M (fillPayload_attackerKnows tr0 _) _
      · exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ tr0
          ⟨projTerm cfg sk, projTerm cfg ct, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro sk ⟨hksk, h⟩
      refine ⟨DY.Signature.attacker_knows_vk sk trN hksk,
        by rw [safeTerm_vk]; exact h.1,
        by rw [noIkB_vk]; trivial,
        by rw [fillAllowed_vk]; exact h.2.2.1,
        by rw [encapKnown_vk]; trivial, ?_⟩
      rw [projTerm_vk]
      exact DY.Signature.attacker_knows_vk _ tr0 h.2.2.2.2
    · intro sk nonce msg ⟨hksk, h1⟩ ⟨hknonce, h2⟩ ⟨hkmsg, h3⟩
      have hne5 : sk ≠ randTerm 5 32 := noIkB_ne_ikB h1.2.1
      have hne11 : nonce ≠ randTerm 11 64 := by
        intro heq; have hs := h2.1; rw [heq, safeTerm_randTerm] at hs; exact hs.1 rfl
      have hne17 : nonce ≠ randTerm 17 64 := by
        intro heq; have hs := h2.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.1 rfl
      have hneA1 : nonce ≠ randTerm (cfg.baseA + 1) 64 := by
        intro heq; have hs := h2.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.2.1 rfl
      have hneA7 : nonce ≠ randTerm (cfg.baseA + 7) 64 := by
        intro heq; have hs := h2.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.2.2.2.1 rfl
      have hne27 : cfg.w.withOpk = true → nonce ≠ randTerm 27 64 := by
        intro hw heq; have hs := h2.1; rw [heq, safeTerm_randTerm] at hs; exact (hs.2.2.2.2.2.2.2 hw).2 rfl
      have hkn : (DY.Signature.sign sk nonce msg).AttackerKnows trN :=
        DY.Signature.attacker_knows_sign sk nonce msg trN hksk hknonce hkmsg
      have hneS1 : ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack ≠ cfg.extraSigSpkA := fun h =>
        hneA1 (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
      have hneS2 : ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack ≠ cfg.extraSigPqA := fun h =>
        hneA7 (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
      have hneS3 : ¬ (cfg.w.withOpk = true ∧
          ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack = extraSigOtB) := fun ⟨hw, h⟩ =>
        hne27 hw (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
      refine ⟨hkn,
        by change SafeTerm cfg ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack; rw [safeTerm_sign]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne5, h1.1, h2.1, h3.1⟩)))),
        by change NoIkBInUnwrap ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack; rw [noIkB_sign]; trivial,
        by change FillAllowed cfg _ ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack; rw [fillAllowed_sign]; exact ⟨fun _ => hkn, h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
        by change EncapKnown cfg tr0 ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack; rw [encapKnown_sign]; trivial, ?_⟩
      change (projTerm cfg ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack).AttackerKnows tr0
      rw [projTerm_sign]
      simp only [hneS1, hneS2, hneS3, ↓reduceIte]
      split
      · exact tagTerm_attackerKnows tr0 cfg.M (fillPayload_attackerKnows tr0 _) _
      · exact DY.Signature.attacker_knows_sign _ _ _ tr0 h1.2.2.2.2 h2.2.2.2.2 h3.2.2.2.2
    · intro a p ⟨hka, h1⟩ ⟨hkp, h2⟩
      have hkn : (DY.Spqr.spqrInit a p).AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrInit.attackerKnowledge _ trN ⟨a, p, rfl, hka, hkp⟩
      refine ⟨hkn,
        by unfold DY.Spqr.spqrInit; rw [safeTerm_spqrInit]; exact ⟨h1.1, h2.1⟩,
        by unfold DY.Spqr.spqrInit; rw [noIkB_spqrInit]; exact ⟨h1.2.1, h2.2.1⟩,
        by unfold DY.Spqr.spqrInit; rw [fillAllowed_spqrInit]; exact ⟨h1.2.2.1, h2.2.2.1⟩,
        by unfold DY.Spqr.spqrInit; rw [encapKnown_spqrInit]; exact ⟨h1.2.2.2.1, h2.2.2.2.1⟩, ?_⟩
      unfold DY.Spqr.spqrInit; rw [projTerm_spqrInit]
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrInit.attackerKnowledge _ tr0
        ⟨projTerm cfg a, projTerm cfg p, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro a p i ⟨hka, h1⟩ ⟨hkp, h2⟩ ⟨hki, h3⟩
      have hkn : (DY.Spqr.spqrChainKey a p i).AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrChainKey.attackerKnowledge _ trN
          ⟨a, p, i, rfl, hka, hkp, hki⟩
      refine ⟨hkn,
        by unfold DY.Spqr.spqrChainKey; rw [safeTerm_spqrChainKey]; exact ⟨h1.1, h2.1, h3.1⟩,
        by unfold DY.Spqr.spqrChainKey; rw [noIkB_spqrChainKey]; trivial,
        by unfold DY.Spqr.spqrChainKey; rw [fillAllowed_spqrChainKey]; exact ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
        by unfold DY.Spqr.spqrChainKey; rw [encapKnown_spqrChainKey]; trivial, ?_⟩
      unfold DY.Spqr.spqrChainKey; rw [projTerm_spqrChainKey]
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrChainKey.attackerKnowledge _ tr0
        ⟨projTerm cfg a, projTerm cfg p, projTerm cfg i, rfl, h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2⟩
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      have hkn : (DY.Spqr.spqrSend st c).1.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendState.attackerKnowledge _ trN ⟨st, c, rfl, hkst, hkc⟩
      have h0 : (projTerm cfg (DY.Spqr.spqrSend st c).1) =
          (DY.Spqr.spqrSend (projTerm cfg st) (projTerm cfg c)).1 :=
        congrArg Prod.fst (projTerm_spqrSend cfg st c)
      refine ⟨hkn, (safeTerm_spqrSend cfg h1.1 h2.1).1,
        by unfold DY.Spqr.spqrSend; dsimp only; rw [noIkB_spqrSendSt]; exact ⟨h1.2.1, h2.2.1⟩,
        (fillAllowed_spqrSend cfg _ h1.2.2.1 h2.2.2.1).1,
        by unfold DY.Spqr.spqrSend; dsimp only; rw [encapKnown_spqrSendSt]; exact ⟨h1.2.2.2.1, h2.2.2.2.1⟩, ?_⟩
      rw [h0]
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendState.attackerKnowledge _ tr0
        ⟨projTerm cfg st, projTerm cfg c, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      have hkn : (DY.Spqr.spqrSend st c).2.1.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendKey.attackerKnowledge _ trN ⟨st, c, rfl, hkst, hkc⟩
      have h0 : (projTerm cfg (DY.Spqr.spqrSend st c).2.1) =
          (DY.Spqr.spqrSend (projTerm cfg st) (projTerm cfg c)).2.1 :=
        congrArg (fun p => p.2.1) (projTerm_spqrSend cfg st c)
      refine ⟨hkn, (safeTerm_spqrSend cfg h1.1 h2.1).2.1, ?_,
        (fillAllowed_spqrSend cfg _ h1.2.2.1 h2.2.2.1).2.1, ?_, ?_⟩
      · unfold DY.Spqr.spqrSend; dsimp only
        cases st.view? DY.Spqr.InitState.SubF
        · rw [noIkB_spqrSendKey]; trivial
        · unfold DY.Spqr.spqrChainKey; rw [noIkB_spqrChainKey]; trivial
      · unfold DY.Spqr.spqrSend; dsimp only
        cases st.view? DY.Spqr.InitState.SubF
        · rw [encapKnown_spqrSendKey]; trivial
        · unfold DY.Spqr.spqrChainKey; rw [encapKnown_spqrChainKey]; trivial
      · rw [h0]
        exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendKey.attackerKnowledge _ tr0
          ⟨projTerm cfg st, projTerm cfg c, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      have hkn : (DY.Spqr.spqrSend st c).2.2.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendMsg.attackerKnowledge _ trN ⟨st, c, rfl, hkst, hkc⟩
      have h0 : (projTerm cfg (DY.Spqr.spqrSend st c).2.2) =
          (DY.Spqr.spqrSend (projTerm cfg st) (projTerm cfg c)).2.2 :=
        congrArg (fun p => p.2.2) (projTerm_spqrSend cfg st c)
      refine ⟨hkn, (safeTerm_spqrSend cfg h1.1 h2.1).2.2,
        by unfold DY.Spqr.spqrSend; dsimp only; rw [noIkB_spqrSendMsg]; trivial,
        (fillAllowed_spqrSend cfg _ h1.2.2.1 h2.2.2.1).2.2,
        by unfold DY.Spqr.spqrSend; dsimp only; rw [encapKnown_spqrSendMsg]; trivial, ?_⟩
      rw [h0]
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendMsg.attackerKnowledge _ tr0
        ⟨projTerm cfg st, projTerm cfg c, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro st m i r hrecv ⟨hkst, h1⟩ ⟨hkm, h2⟩
      have hkn : r.1.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvState.attackerKnowledge _ trN
          ⟨st, m, i, r, hrecv, rfl, hkst, hkm⟩
      have hr1 : r.1 = ({ st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack := by
        unfold DY.Spqr.spqrRecv at hrecv
        split at hrecv; cases hrecv
        cases hv : st.view? DY.Spqr.InitState.SubF with
        | none => rw [hv] at hrecv; injection hrecv with h'; rw [← h']
        | some x =>
          rw [hv] at hrecv; dsimp only at hrecv
          cases hd : DY.Spqr.spqrParamsDir? x.params with
          | none => rw [hd] at hrecv; cases hrecv
          | some _ => rw [hd] at hrecv; injection hrecv with h'; rw [← h']
      have hrecv0 : DY.Spqr.spqrRecv (projTerm cfg st) (projTerm cfg m) i =
          some (projTerm cfg r.1, projTerm cfg r.2) := by
        rw [← projTerm_spqrRecv, hrecv]; rfl
      refine ⟨hkn, (safeTerm_spqrRecv cfg h1.1 h2.1 hrecv).1,
        by rw [hr1, noIkB_spqrRecvSt]; exact ⟨h1.2.1, h2.2.1⟩,
        (fillAllowed_spqrRecv cfg _ h1.2.2.1 h2.2.2.1 hrecv).1,
        by rw [hr1, encapKnown_spqrRecvSt]; exact ⟨h1.2.2.2.1, h2.2.2.2.1⟩, ?_⟩
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvState.attackerKnowledge _ tr0
        ⟨projTerm cfg st, projTerm cfg m, i, _, hrecv0, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro st m i r hrecv ⟨hkst, h1⟩ ⟨hkm, h2⟩
      have hkn : r.2.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvKey.attackerKnowledge _ trN
          ⟨st, m, i, r, hrecv, rfl, hkst, hkm⟩
      have hrecv0 : DY.Spqr.spqrRecv (projTerm cfg st) (projTerm cfg m) i =
          some (projTerm cfg r.1, projTerm cfg r.2) := by
        rw [← projTerm_spqrRecv, hrecv]; rfl
      have hno2 : NoIkBInUnwrap r.2 ∧ EncapKnown cfg tr0 r.2 := by
        unfold DY.Spqr.spqrRecv at hrecv
        split at hrecv; cases hrecv
        cases hv : st.view? DY.Spqr.InitState.SubF with
        | none =>
          rw [hv] at hrecv; injection hrecv with h'; rw [← h']
          exact ⟨by rw [noIkB_spqrRecvKey]; trivial, by rw [encapKnown_spqrRecvKey]; trivial⟩
        | some x =>
          rw [hv] at hrecv; dsimp only at hrecv
          cases hd : DY.Spqr.spqrParamsDir? x.params with
          | none => rw [hd] at hrecv; cases hrecv
          | some _ =>
            rw [hd] at hrecv; injection hrecv with h'; rw [← h']
            dsimp only; split
            · unfold DY.Spqr.zeroKey
              exact ⟨by change NoIkBInUnwrap ({ lit := _ } : DY.Literal.Literal.SubF DY.Bytes).pack; rw [noIkB_lit]; trivial,
                     by change EncapKnown cfg tr0 ({ lit := _ } : DY.Literal.Literal.SubF DY.Bytes).pack; rw [encapKnown_lit]; trivial⟩
            · unfold DY.Spqr.spqrChainKey
              exact ⟨by rw [noIkB_spqrChainKey]; trivial, by rw [encapKnown_spqrChainKey]; trivial⟩
      refine ⟨hkn, (safeTerm_spqrRecv cfg h1.1 h2.1 hrecv).2, hno2.1,
        (fillAllowed_spqrRecv cfg _ h1.2.2.1 h2.2.2.1 hrecv).2, hno2.2, ?_⟩
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvKey.attackerKnowledge _ tr0
        ⟨projTerm cfg st, projTerm cfg m, i, _, hrecv0, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro x ⟨hkx, h⟩
      have haN : x.authKey.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN
          (Or.inl ⟨x, hkx, Or.inl rfl⟩)
      have hpN : x.params.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN
          (Or.inl ⟨x, hkx, Or.inr rfl⟩)
      have h0 : ({ authKey := projTerm cfg x.authKey, params := projTerm cfg x.params } :
          DY.Spqr.InitState.SubF DY.Bytes).pack.AttackerKnows tr0 := by
        rw [← projTerm_spqrInit]; exact h.2.2.2.2
      have ha0 : (projTerm cfg x.authKey).AttackerKnows tr0 :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0
          (Or.inl ⟨_, h0, Or.inl rfl⟩)
      have hp0 : (projTerm cfg x.params).AttackerKnows tr0 :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0
          (Or.inl ⟨_, h0, Or.inr rfl⟩)
      exact ⟨⟨haN, ((safeTerm_spqrInit cfg x).mp h.1).1, ((noIkB_spqrInit x).mp h.2.1).1,
              ((fillAllowed_spqrInit cfg _ x).mp h.2.2.1).1, ((encapKnown_spqrInit cfg tr0 x).mp h.2.2.2.1).1, ha0⟩,
             ⟨hpN, ((safeTerm_spqrInit cfg x).mp h.1).2, ((noIkB_spqrInit x).mp h.2.1).2,
              ((fillAllowed_spqrInit cfg _ x).mp h.2.2.1).2, ((encapKnown_spqrInit cfg tr0 x).mp h.2.2.2.1).2, hp0⟩⟩
    · intro x ⟨hkx, h⟩
      have h1N : x.st.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN
          (Or.inr (Or.inl ⟨x, hkx, Or.inl rfl⟩))
      have h2N : x.coins.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN
          (Or.inr (Or.inl ⟨x, hkx, Or.inr rfl⟩))
      have h0 : ({ st := projTerm cfg x.st, coins := projTerm cfg x.coins } :
          DY.Spqr.SendState.SubF DY.Bytes).pack.AttackerKnows tr0 := by
        rw [← projTerm_spqrSendSt]; exact h.2.2.2.2
      have h10 : (projTerm cfg x.st).AttackerKnows tr0 :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0
          (Or.inr (Or.inl ⟨_, h0, Or.inl rfl⟩))
      have h20 : (projTerm cfg x.coins).AttackerKnows tr0 :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0
          (Or.inr (Or.inl ⟨_, h0, Or.inr rfl⟩))
      exact ⟨⟨h1N, ((safeTerm_spqrSendSt cfg x).mp h.1).1, ((noIkB_spqrSendSt x).mp h.2.1).1,
              ((fillAllowed_spqrSendSt cfg _ x).mp h.2.2.1).1, ((encapKnown_spqrSendSt cfg tr0 x).mp h.2.2.2.1).1, h10⟩,
             ⟨h2N, ((safeTerm_spqrSendSt cfg x).mp h.1).2, ((noIkB_spqrSendSt x).mp h.2.1).2,
              ((fillAllowed_spqrSendSt cfg _ x).mp h.2.2.1).2, ((encapKnown_spqrSendSt cfg tr0 x).mp h.2.2.2.1).2, h20⟩⟩
    · intro x ⟨hkx, h⟩
      have h1N : x.st.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN
          (Or.inr (Or.inr ⟨x, hkx, Or.inl rfl⟩))
      have h2N : x.msg.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN
          (Or.inr (Or.inr ⟨x, hkx, Or.inr rfl⟩))
      have h0 : ({ st := projTerm cfg x.st, msg := projTerm cfg x.msg } :
          DY.Spqr.RecvState.SubF DY.Bytes).pack.AttackerKnows tr0 := by
        rw [← projTerm_spqrRecvSt]; exact h.2.2.2.2
      have h10 : (projTerm cfg x.st).AttackerKnows tr0 :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0
          (Or.inr (Or.inr ⟨_, h0, Or.inl rfl⟩))
      have h20 : (projTerm cfg x.msg).AttackerKnows tr0 :=
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0
          (Or.inr (Or.inr ⟨_, h0, Or.inr rfl⟩))
      exact ⟨⟨h1N, ((safeTerm_spqrRecvSt cfg x).mp h.1).1, ((noIkB_spqrRecvSt x).mp h.2.1).1,
              ((fillAllowed_spqrRecvSt cfg _ x).mp h.2.2.1).1, ((encapKnown_spqrRecvSt cfg tr0 x).mp h.2.2.2.1).1, h10⟩,
             ⟨h2N, ((safeTerm_spqrRecvSt cfg x).mp h.1).2, ((noIkB_spqrRecvSt x).mp h.2.1).2,
              ((fillAllowed_spqrRecvSt cfg _ x).mp h.2.2.1).2, ((encapKnown_spqrRecvSt cfg tr0 x).mp h.2.2.2.1).2, h20⟩⟩
    · intro x ⟨hk1, h1⟩ ⟨hk2, h2⟩ ⟨hk3, h3⟩
      have hkn : x.pack.AttackerKnows trN :=
        DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ trN hk1 hk2 hk3
      refine ⟨hkn, by rw [safeTerm_trWire]; exact ⟨h1.1, h2.1, h3.1⟩,
        by rw [noIkB_trWire]; exact ⟨h1.2.1, h2.2.1, h3.2.1⟩,
        by rw [fillAllowed_trWire]; exact ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
        by rw [encapKnown_trWire]; exact ⟨h1.2.2.2.1, h2.2.2.2.1, h3.2.2.2.1⟩, ?_⟩
      rw [projTerm_trWire]
      exact DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ tr0 h1.2.2.2.2 h2.2.2.2.2 h3.2.2.2.2
    · intro x ⟨hkx, h⟩
      have ⟨hk1, hk2, hk3⟩ := DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ trN hkx
      have h0 : ({ x with senderRatchetKey := projTerm cfg x.senderRatchetKey,
                          ciphertext := projTerm cfg x.ciphertext,
                          pqRatchet := projTerm cfg x.pqRatchet } :
          DY.TrWire.TrWireMsg.SubF DY.Bytes).pack.AttackerKnows tr0 := by
        rw [← projTerm_trWire]; exact h.2.2.2.2
      have ⟨h10, h20, h30⟩ := DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr0 h0
      exact ⟨⟨hk1, ((safeTerm_trWire cfg x).mp h.1).1, ((noIkB_trWire x).mp h.2.1).1,
              ((fillAllowed_trWire cfg _ x).mp h.2.2.1).1, ((encapKnown_trWire cfg tr0 x).mp h.2.2.2.1).1, h10⟩,
             ⟨hk2, ((safeTerm_trWire cfg x).mp h.1).2.1, ((noIkB_trWire x).mp h.2.1).2.1,
              ((fillAllowed_trWire cfg _ x).mp h.2.2.1).2.1, ((encapKnown_trWire cfg tr0 x).mp h.2.2.2.1).2.1, h20⟩,
             ⟨hk3, ((safeTerm_trWire cfg x).mp h.1).2.2, ((noIkB_trWire x).mp h.2.1).2.2,
              ((fillAllowed_trWire cfg _ x).mp h.2.2.1).2.2, ((encapKnown_trWire cfg tr0 x).mp h.2.2.2.1).2.2, h30⟩⟩
  exact (hInv b hk).2

/-! ## 5. Reverse Attacker-Knowledge Preservation (`unprojTerm_attackerKnows`) -/

/-- The extra setup public terms in `setupTraceN ks` that `unprojTerm` can recover from tag terms. -/
@[expose] def ExtraSetupKnown (cfg : ProjCfg) (trN : ExecTrace) : Prop :=
  cfg.extraPubSpkA.AttackerKnows trN ∧
  cfg.extraSigSpkA.AttackerKnows trN ∧
  cfg.extraPubPqA.AttackerKnows trN ∧
  cfg.extraSigPqA.AttackerKnows trN ∧
  (cfg.w.withOpk = true → extraPubOtB.AttackerKnows trN ∧ extraSigOtB.AttackerKnows trN)

/-- Terms constructed purely from `literalToBytes` and `concat` (e.g. `zeroPad`, `zeroTree`,
`setupPayload`, `fillPayload`, and `tagTerm` halves). -/
inductive PureLitConcat : DY.Bytes → Prop where
  | lit (b : ByteArray) : PureLitConcat (DY.Literal.literalToBytes b)
  | concat {l r : DY.Bytes} : PureLitConcat l → PureLitConcat r →
      PureLitConcat (DY.Concat.concat l r)

theorem pureLitConcat_litOf (v : HwBytes) : PureLitConcat (litOf v) :=
  .lit _

theorem pureLitConcat_zeroPad : ∀ n, PureLitConcat (zeroPad n)
  | 0 => pureLitConcat_litOf []
  | n + 1 => .concat (pureLitConcat_zeroPad n) (pureLitConcat_litOf [])

theorem pureLitConcat_zeroList : ∀ xs : List Nat, PureLitConcat (zeroList xs)
  | [] => pureLitConcat_litOf []
  | n :: ns => .concat (.concat (pureLitConcat_litOf []) (pureLitConcat_zeroPad n))
      (pureLitConcat_zeroList ns)

theorem pureLitConcat_zeroListList : ∀ xss : List (List Nat), PureLitConcat (zeroListList xss)
  | [] => pureLitConcat_litOf []
  | xs :: xss => .concat (.concat (pureLitConcat_litOf []) (pureLitConcat_zeroList xs))
      (pureLitConcat_zeroListList xss)

theorem pureLitConcat_zeroTree (t : DY.Bytes) : PureLitConcat (zeroTree t) :=
  zeroTree_closed .lit (fun _ _ => .concat) t

theorem pureLitConcat_setupPayload (k : Nat) : PureLitConcat (setupPayload k) :=
  .concat (pureLitConcat_litOf []) (pureLitConcat_zeroPad k)

theorem pureLitConcat_fillPayload (t : DY.Bytes) : PureLitConcat (fillPayload t) :=
  .concat (pureLitConcat_zeroPad 1) (pureLitConcat_zeroTree t)

theorem unprojTerm_pureLitConcat_attackerKnows (cfg : ProjCfg) {trN : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN) {w : DY.Bytes} (hw : PureLitConcat w) :
    (unprojTerm cfg (·.AttackerKnows trN) w).AttackerKnows trN := by
  induction hw with
  | lit b =>
    rw [unprojTerm_literalToBytes]
    exact attackerKnows_literalToBytes b trN
  | @concat l r _ _ ihl ihr =>
    rw [unprojTerm_concat]
    split; exact hExtra.1
    split; exact hExtra.2.1
    split; exact hExtra.2.2.1
    split; exact hExtra.2.2.2.1
    split; · rename_i h; exact (hExtra.2.2.2.2 h.1).1
    split; · rename_i h; exact (hExtra.2.2.2.2 h.1).2
    cases l.view? DY.Literal.Literal.SubF with
    | none => exact DY.Concat.attacker_knows_concat _ _ trN ihl ihr
    | some _ =>
      cases r.view? DY.Concat.Concat.SubF with
      | none => exact DY.Concat.attacker_knows_concat _ _ trN ihl ihr
      | some cr =>
        dsimp only
        split
        · cases cr.rhs.view? DY.Concat.Concat.SubF with
          | none => exact DY.Concat.attacker_knows_concat _ _ trN ihl ihr
          | some cp =>
            dsimp only
            split
            · split
              · rename_i h; exact (Classical.choose_spec h).2.2
              · exact DY.Concat.attacker_knows_concat _ _ trN ihl ihr
            · exact DY.Concat.attacker_knows_concat _ _ trN ihl ihr
        · exact DY.Concat.attacker_knows_concat _ _ trN ihl ihr

private theorem view?_eq_none_of_isFillTerm {F : Type → Type} [DY.SubBytesFunctor F]
    [DY.BytesFunctor.Has F]
    (hPk : ∀ x : DY.PQKem.Pk.SubF DY.Bytes, x.pack.view? F = none)
    (hSign : ∀ x : DY.Signature.Sign.SubF DY.Bytes, x.pack.view? F = none)
    (hRej : ∀ x : DY.PQKem.RejKey.SubF DY.Bytes, x.pack.view? F = none)
    {u : DY.Bytes} (h : isFillTerm u) : u.view? F = none := by
  rcases h with h1 | h2 | h3
  · cases hv : u.view? DY.PQKem.Pk.SubF with
    | none => rw [hv] at h1; cases h1
    | some x =>
      have hp := DY.Bytes.pack_view? DY.PQKem.Pk.SubF u
      rw [hv] at hp; rw [← hp]; exact hPk x
  · cases hv : u.view? DY.Signature.Sign.SubF with
    | none => rw [hv] at h2; cases h2
    | some x =>
      have hp := DY.Bytes.pack_view? DY.Signature.Sign.SubF u
      rw [hv] at hp; rw [← hp]; exact hSign x
  · cases hv : u.view? DY.PQKem.RejKey.SubF with
    | none => rw [hv] at h3; cases h3
    | some x =>
      have hp := DY.Bytes.pack_view? DY.PQKem.RejKey.SubF u
      rw [hv] at hp; rw [← hp]; exact hRej x

private theorem unprojTerm_view?_eq_map {F : Type → Type} [DY.SubBytesFunctor F]
    [DY.BytesFunctor.Has F] (g : F DY.Bytes → F DY.Bytes) (cfg : ProjCfg) (af : DY.Bytes → Prop)
    (hSome : ∀ x : F DY.Bytes, unprojTerm cfg af (DY.BytesView.pack x) = DY.BytesView.pack (g x))
    (hNone : ∀ t : DY.Bytes, t.view? F = none → (unprojTerm cfg af t).view? F = none)
    (t : DY.Bytes) :
    (unprojTerm cfg af t).view? F = (t.view? F).map g := by
  cases hv : t.view? F with
  | none => exact hNone t hv
  | some x =>
    have hp := DY.Bytes.pack_view? F t
    rw [hv] at hp; rw [← hp, hSome x, DY.BytesView.view_pack]; rfl

private theorem ctorIdx_of_isFillTerm {t : DY.Bytes} (h : isFillTerm t) :
    ctorIdx t = 9 ∨ ctorIdx t = 12 ∨ ctorIdx t = 14 := by
  rcases h with h1 | h2 | h3
  · cases hv : t.view? DY.PQKem.Pk.SubF with
    | none => rw [hv] at h1; cases h1
    | some x =>
      have hp := DY.Bytes.pack_view? DY.PQKem.Pk.SubF t
      rw [hv] at hp; left; rw [← hp]; exact ctorIdx_kemPk x
  · cases hv : t.view? DY.Signature.Sign.SubF with
    | none => rw [hv] at h2; cases h2
    | some x =>
      have hp := DY.Bytes.pack_view? DY.Signature.Sign.SubF t
      rw [hv] at hp; right; right; rw [← hp]; exact ctorIdx_sign x
  · cases hv : t.view? DY.PQKem.RejKey.SubF with
    | none => rw [hv] at h3; cases h3
    | some x =>
      have hp := DY.Bytes.pack_view? DY.PQKem.RejKey.SubF t
      rw [hv] at hp; right; left; rw [← hp]; exact ctorIdx_kemRej x

private theorem unprojTerm_ctorIdx (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    ctorIdx (unprojTerm cfg af t) = ctorIdx t ∨
    ctorIdx (unprojTerm cfg af t) = 3 ∨
    ctorIdx (unprojTerm cfg af t) = 9 ∨
    ctorIdx (unprojTerm cfg af t) = 12 ∨
    ctorIdx (unprojTerm cfg af t) = 14 := by
  refine composedBytes_ind
    (P := fun u =>
      ctorIdx (unprojTerm cfg af u) = ctorIdx u ∨
      ctorIdx (unprojTerm cfg af u) = 3 ∨
      ctorIdx (unprojTerm cfg af u) = 9 ∨
      ctorIdx (unprojTerm cfg af u) = 12 ∨
      ctorIdx (unprojTerm cfg af u) = 14)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; left; rw [unprojTerm_rand]
  · intro x; left; rw [unprojTerm_lit]
  · intro x _ _
    have hx : x.pack = DY.Concat.concat x.lhs x.rhs := rfl
    rw [hx, unprojTerm_concat]
    split; · right; left; unfold extraPubSpkA; exact ctorIdx_dhPk_fun _
    split; · right; right; right; right; unfold extraSigSpkA; exact ctorIdx_sign_fun _ _ _
    split; · right; right; left; unfold extraPubPqA; exact ctorIdx_kemPk_fun _
    split; · right; right; right; right; unfold extraSigPqA; exact ctorIdx_sign_fun _ _ _
    split; · right; right; left; unfold extraPubOtB; exact ctorIdx_kemPk_fun _
    split; · right; right; right; right; unfold extraSigOtB; exact ctorIdx_sign_fun _ _ _
    cases x.lhs.view? DY.Literal.Literal.SubF with
    | none => left; dsimp only; rw [ctorIdx_concat_fun, ctorIdx_concat_fun]
    | some _ =>
      cases x.rhs.view? DY.Concat.Concat.SubF with
      | none => left; dsimp only; rw [ctorIdx_concat_fun, ctorIdx_concat_fun]
      | some cr =>
        dsimp only; split
        · cases cr.rhs.view? DY.Concat.Concat.SubF with
          | none => left; dsimp only; rw [ctorIdx_concat_fun, ctorIdx_concat_fun]
          | some cp =>
            dsimp only; split
            · split
              · rename_i hex
                rcases ctorIdx_of_isFillTerm (Classical.choose_spec hex).2.1 with h | h | h
                · right; right; left; exact h
                · right; right; right; left; exact h
                · right; right; right; right; exact h
              · left; rw [ctorIdx_concat_fun, ctorIdx_concat_fun]
            · left; rw [ctorIdx_concat_fun, ctorIdx_concat_fun]
        · left; rw [ctorIdx_concat_fun, ctorIdx_concat_fun]
  · intro x _; left; change ctorIdx (unprojTerm cfg af (DY.DiffieHellman.dhPk x.sk)) = _; rw [unprojTerm_dhPk, ctorIdx_dhPk_fun, ctorIdx_dhPk]
  · intro x _ _; left; rw [unprojTerm_dh_pack, ctorIdx_dh]; exact ctorIdx_dh_fun _ _
  · intro x _ _; left; change ctorIdx (unprojTerm cfg af (DY.KdfExtract.kdfExtract x.salt x.ikm)) = _; rw [unprojTerm_kdf, ctorIdx_kdf_fun, ctorIdx_kdf]
  · intro x _ _ _; left; change ctorIdx (unprojTerm cfg af (DY.SymEnc.symEnc x.key x.iv x.msg)) = _; rw [unprojTerm_sym, ctorIdx_sym_fun, ctorIdx_sym]
  · intro x _; left; change ctorIdx (unprojTerm cfg af (DY.Trunc.trunc8 x.input)) = _; rw [unprojTerm_trunc, ctorIdx_trunc_fun, ctorIdx_trunc]
  · intro x _; left; rw [unprojTerm_var, ctorIdx_var, ctorIdx_var]
  · intro x _; left; change ctorIdx (unprojTerm cfg af (DY.PQKem.kemPk x.sk)) = _; rw [unprojTerm_kemPk, ctorIdx_kemPk_fun, ctorIdx_kemPk]
  · intro x _ _; left; rw [unprojTerm_kemEncap, ctorIdx_kemEncap, ctorIdx_kemEncap]
  · intro x _ _; left; rw [unprojTerm_kemSS, ctorIdx_kemSS, ctorIdx_kemSS]
  · intro x _ _; left; rw [unprojTerm_kemRej, ctorIdx_kemRej, ctorIdx_kemRej]
  · intro x _; left; change ctorIdx (unprojTerm cfg af (DY.Signature.vk x.sk)) = _; rw [unprojTerm_vk, ctorIdx_vk_fun, ctorIdx_vk]
  · intro x _ _ _; left; rw [unprojTerm_sign, ctorIdx_sign_fun, ctorIdx_sign]
  · intro x _ _; left; rw [unprojTerm_spqrInit, ctorIdx_spqrInit, ctorIdx_spqrInit]
  · intro x _ _; left; rw [unprojTerm_spqrSendSt, ctorIdx_spqrSendSt, ctorIdx_spqrSendSt]
  · intro x _ _; left; rw [unprojTerm_spqrSendKey, ctorIdx_spqrSendKey, ctorIdx_spqrSendKey]
  · intro x _ _; left; rw [unprojTerm_spqrSendMsg, ctorIdx_spqrSendMsg, ctorIdx_spqrSendMsg]
  · intro x _ _; left; rw [unprojTerm_spqrRecvSt, ctorIdx_spqrRecvSt, ctorIdx_spqrRecvSt]
  · intro x _ _; left; rw [unprojTerm_spqrRecvKey, ctorIdx_spqrRecvKey, ctorIdx_spqrRecvKey]
  · intro x _ _ _; left; rw [unprojTerm_spqrChainKey, ctorIdx_spqrChainKey, ctorIdx_spqrChainKey]
  · intro x _ _ _; left; rw [unprojTerm_trWire, ctorIdx_trWire, ctorIdx_trWire]

private theorem unprojTerm_view?_eq_none_of_ctorIdx
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (k : Nat) (hk_ne : k ≠ 3 ∧ k ≠ 9 ∧ k ≠ 12 ∧ k ≠ 14)
    (hSome : ∀ x : F DY.Bytes, ctorIdx (DY.BytesView.pack x) = k)
    (hInv : ∀ t : DY.Bytes, ctorIdx t = k → (t.view? F).isSome = true)
    (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) (hv : t.view? F = none) :
    (unprojTerm cfg af t).view? F = none := by
  have ht_ne : ctorIdx t ≠ k := fun heq => by
    have hs := hInv t heq; rw [hv] at hs; cases hs
  have hp_ne : ctorIdx (unprojTerm cfg af t) ≠ k := by
    rcases unprojTerm_ctorIdx cfg af t with h | h | h | h | h <;> omega
  cases hvp : (unprojTerm cfg af t).view? F with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? F (unprojTerm cfg af t)
    rw [hvp] at hp
    exact absurd (hp ▸ hSome x) hp_ne

theorem unprojTerm_view?_lit (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    (unprojTerm cfg af t).view? DY.Literal.Literal.SubF = t.view? DY.Literal.Literal.SubF := by
  have h := unprojTerm_view?_eq_map id cfg af (fun x => unprojTerm_lit cfg af x)
    (unprojTerm_view?_eq_none_of_ctorIdx 1 (by omega) ctorIdx_lit
      (fun u => (ctorIdx_elim u).2.1) cfg af) t
  simpa using h

theorem unprojTerm_bytesToLiteral (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    DY.Literal.bytesToLiteral (unprojTerm cfg af t) = DY.Literal.bytesToLiteral t := by
  simp only [DY.Literal.bytesToLiteral, unprojTerm_view?_lit]

theorem unprojTerm_view?_var (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    (unprojTerm cfg af t).view? DY.X25519.Variant.SubF =
      (t.view? DY.X25519.Variant.SubF).map (fun x => { x with key := unprojTerm cfg af x.key }) :=
  unprojTerm_view?_eq_map (fun x => { x with key := unprojTerm cfg af x.key }) cfg af
    (fun x => unprojTerm_var cfg af x)
    (unprojTerm_view?_eq_none_of_ctorIdx 8 (by omega) ctorIdx_var
      (fun u => (ctorIdx_elim u).2.2.2.1) cfg af) t

theorem unprojTerm_normalizeX25519Key (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    unprojTerm cfg af (DY.X25519.normalizeX25519Key t) =
      DY.X25519.normalizeX25519Key (unprojTerm cfg af t) := by
  simp only [DY.X25519.normalizeX25519Key, unprojTerm_view?_var]
  cases t.view? DY.X25519.Variant.SubF <;> rfl

theorem unprojTerm_x25519TorsionVariant (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes)
    (v : Fin 4) (tor : Fin 8) :
    unprojTerm cfg af (DY.X25519.x25519TorsionVariant t v tor) =
      DY.X25519.x25519TorsionVariant (unprojTerm cfg af t) v tor := by
  simp only [DY.X25519.x25519TorsionVariant]
  split
  · exact unprojTerm_normalizeX25519Key cfg af t
  · rw [unprojTerm_var, unprojTerm_normalizeX25519Key]

theorem unprojTerm_view?_spqrInit (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    (unprojTerm cfg af t).view? DY.Spqr.InitState.SubF =
      (t.view? DY.Spqr.InitState.SubF).map
        (fun x => { authKey := unprojTerm cfg af x.authKey, params := unprojTerm cfg af x.params }) :=
  unprojTerm_view?_eq_map
    (fun x => { authKey := unprojTerm cfg af x.authKey, params := unprojTerm cfg af x.params }) cfg af
    (fun x => unprojTerm_spqrInit cfg af x)
    (unprojTerm_view?_eq_none_of_ctorIdx 15 (by omega) ctorIdx_spqrInit
      (fun u => (ctorIdx_elim u).2.2.2.2.2.2.1) cfg af) t

theorem unprojTerm_spqrEmptyMsg (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    DY.Spqr.spqrEmptyMsg (unprojTerm cfg af t) = DY.Spqr.spqrEmptyMsg t := by
  simp only [DY.Spqr.spqrEmptyMsg, unprojTerm_bytesToLiteral]

theorem unprojTerm_spqrParamsDir? (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    DY.Spqr.spqrParamsDir? (unprojTerm cfg af t) = DY.Spqr.spqrParamsDir? t := by
  simp only [DY.Spqr.spqrParamsDir?, unprojTerm_bytesToLiteral]

theorem unprojTerm_spqrSend (cfg : ProjCfg) (af : DY.Bytes → Prop) (st coins : DY.Bytes) :
    (unprojTerm cfg af (DY.Spqr.spqrSend st coins).1,
     unprojTerm cfg af (DY.Spqr.spqrSend st coins).2.1,
     unprojTerm cfg af (DY.Spqr.spqrSend st coins).2.2) =
    DY.Spqr.spqrSend (unprojTerm cfg af st) (unprojTerm cfg af coins) := by
  simp only [DY.Spqr.spqrSend, unprojTerm_view?_spqrInit]
  cases st.view? DY.Spqr.InitState.SubF with
  | none =>
    simp only [Option.map_none, unprojTerm_spqrSendSt, unprojTerm_spqrSendKey, unprojTerm_spqrSendMsg]
  | some x =>
    simp only [Option.map_some, DY.Spqr.spqrChainKey, DY.Spqr.encodeSpqrIndexTerm,
      unprojTerm_spqrSendSt, unprojTerm_spqrChainKey, unprojTerm_spqrSendMsg, unprojTerm_literalToBytes]

theorem unprojTerm_spqrRecv (cfg : ProjCfg) (af : DY.Bytes → Prop) (st msg : DY.Bytes) (idx : UInt32) :
    (DY.Spqr.spqrRecv st msg idx).map (fun r => (unprojTerm cfg af r.1, unprojTerm cfg af r.2)) =
      DY.Spqr.spqrRecv (unprojTerm cfg af st) (unprojTerm cfg af msg) idx := by
  simp only [DY.Spqr.spqrRecv, unprojTerm_spqrEmptyMsg, unprojTerm_view?_spqrInit]
  cases hemp : DY.Spqr.spqrEmptyMsg msg with
  | true => simp only [↓reduceIte, Option.map_none]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.view? DY.Spqr.InitState.SubF with
    | none =>
      simp only [Option.map_none, Option.map_some, unprojTerm_spqrRecvSt, unprojTerm_spqrRecvKey]
    | some x =>
      simp only [Option.map_some, unprojTerm_spqrParamsDir?]
      cases DY.Spqr.spqrParamsDir? x.params with
      | none => rfl
      | some dir =>
        simp only [Option.map_some, unprojTerm_spqrRecvSt]
        by_cases h0 : idx = 0
        · simp only [h0, ↓reduceIte, DY.Spqr.zeroKey, unprojTerm_literalToBytes]
        · simp only [h0, ↓reduceIte, DY.Spqr.spqrChainKey, DY.Spqr.encodeSpqrDirectionParams,
            DY.Spqr.encodeSpqrIndexTerm, unprojTerm_spqrChainKey, unprojTerm_literalToBytes]

private theorem unprojTerm_split_both (cfg : ProjCfg) {trN : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN) {l r : DY.Bytes}
    (hc : (unprojTerm cfg (·.AttackerKnows trN) (DY.Concat.concat l r)).AttackerKnows trN) :
    (unprojTerm cfg (·.AttackerKnows trN) l).AttackerKnows trN ∧
    (unprojTerm cfg (·.AttackerKnows trN) r).AttackerKnows trN := by
  have htag : ∀ pay v, DY.Concat.concat l r = tagTerm cfg.M pay v → PureLitConcat pay →
      (unprojTerm cfg (·.AttackerKnows trN) l).AttackerKnows trN ∧
      (unprojTerm cfg (·.AttackerKnows trN) r).AttackerKnows trN := by
    intro pay v heq hpay
    obtain ⟨rfl, rfl⟩ := concat_inj heq
    exact ⟨unprojTerm_pureLitConcat_attackerKnows cfg hExtra (pureLitConcat_litOf v),
           unprojTerm_pureLitConcat_attackerKnows cfg hExtra (.concat (pureLitConcat_zeroPad cfg.M) hpay)⟩
  rw [unprojTerm_concat] at hc
  split at hc
  · rename_i heq; exact htag _ _ heq (pureLitConcat_setupPayload 0)
  split at hc
  · rename_i heq; exact htag _ _ heq (pureLitConcat_setupPayload 1)
  split at hc
  · rename_i heq; exact htag _ _ heq (pureLitConcat_setupPayload 2)
  split at hc
  · rename_i heq; exact htag _ _ heq (pureLitConcat_setupPayload 3)
  split at hc
  · rename_i h; exact htag _ _ h.2 (pureLitConcat_setupPayload 4)
  split at hc
  · rename_i h; exact htag _ _ h.2 (pureLitConcat_setupPayload 5)
  cases hl : l.view? DY.Literal.Literal.SubF with
  | none =>
    rw [hl] at hc; dsimp only at hc
    have hsp := DY.Concat.attacker_knows_split _ (unprojTerm cfg (·.AttackerKnows trN) l).length trN hc
    rw [DY.Concat.split_concat] at hsp; exact hsp
  | some bl =>
    cases hr : r.view? DY.Concat.Concat.SubF with
    | none =>
      rw [hl, hr] at hc; dsimp only at hc
      have hsp := DY.Concat.attacker_knows_split _ (unprojTerm cfg (·.AttackerKnows trN) l).length trN hc
      rw [DY.Concat.split_concat] at hsp; exact hsp
    | some cr =>
      rcases cr with ⟨crL, crR⟩
      rw [hl, hr] at hc; dsimp only at hc
      by_cases hzp : crL = zeroPad cfg.M
      · simp only [hzp, ↓reduceIte] at hc
        cases hpay : crR.view? DY.Concat.Concat.SubF with
        | none =>
          rw [hpay] at hc; dsimp only at hc
          have hsp := DY.Concat.attacker_knows_split _ (unprojTerm cfg (·.AttackerKnows trN) l).length trN hc
          rw [DY.Concat.split_concat] at hsp; exact hsp
        | some cp =>
          rcases cp with ⟨cpL, cpR⟩
          rw [hpay] at hc; dsimp only at hc
          by_cases h1 : cpL = zeroPad 1
          · simp only [h1, ↓reduceIte] at hc
            split at hc
            · rename_i hex
              have hl_eq : l = DY.Literal.literalToBytes bl.lit := by
                have hp := DY.Bytes.pack_view? DY.Literal.Literal.SubF l
                rw [hl] at hp; exact hp.symm
              have hpay_eq : crR = DY.Concat.concat (zeroPad 1) (zeroTree (Classical.choose hex)) := by
                have hp := DY.Bytes.pack_view? DY.Concat.Concat.SubF crR
                rw [hpay] at hp; dsimp only at hp
                rw [← h1, (Classical.choose_spec hex).1]; exact hp.symm
              have hr_eq : r = DY.Concat.concat (zeroPad cfg.M) crR := by
                have hp := DY.Bytes.pack_view? DY.Concat.Concat.SubF r
                rw [hr] at hp; dsimp only at hp; rw [← hzp]; exact hp.symm
              exact ⟨unprojTerm_pureLitConcat_attackerKnows cfg hExtra (hl_eq ▸ .lit bl.lit),
                     unprojTerm_pureLitConcat_attackerKnows cfg hExtra
                       (hr_eq ▸ .concat (pureLitConcat_zeroPad cfg.M)
                         (hpay_eq ▸ pureLitConcat_fillPayload (Classical.choose hex)))⟩
            · have hsp := DY.Concat.attacker_knows_split _ (unprojTerm cfg (·.AttackerKnows trN) l).length trN hc
              rw [DY.Concat.split_concat] at hsp; exact hsp
          · simp only [h1, ↓reduceIte] at hc
            have hsp := DY.Concat.attacker_knows_split _ (unprojTerm cfg (·.AttackerKnows trN) l).length trN hc
            rw [DY.Concat.split_concat] at hsp; exact hsp
      · simp only [hzp, ↓reduceIte] at hc
        have hsp := DY.Concat.attacker_knows_split _ (unprojTerm cfg (·.AttackerKnows trN) l).length trN hc
        rw [DY.Concat.split_concat] at hsp; exact hsp

/-- Reverse attacker-knowledge preservation: if every base-known message of `tr0` unprojects to
an attacker-known term on `trN` and `ExtraSetupKnown cfg trN` holds, then every `b.AttackerKnows tr0`
unprojects to an attacker-known term on `trN`. -/
theorem unprojTerm_attackerKnows (cfg : ProjCfg) {trN tr0 : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN)
    (hBase : ∀ b, tr0.BaseAttackerKnows b → (unprojTerm cfg (·.AttackerKnows trN) b).AttackerKnows trN)
    {b : DY.Bytes} (hk : b.AttackerKnows tr0) :
    (unprojTerm cfg (·.AttackerKnows trN) b).AttackerKnows trN := by
  let af : DY.Bytes → Prop := (·.AttackerKnows trN)
  refine composed_attackerKnows_ind
    (P := fun x => (unprojTerm cfg af x).AttackerKnows trN)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hk
  · exact hBase
  · intro bs; rw [unprojTerm_literalToBytes]; exact attackerKnows_literalToBytes bs trN
  · intro l r hl hr
    rw [unprojTerm_concat]
    split; exact hExtra.1
    split; exact hExtra.2.1
    split; exact hExtra.2.2.1
    split; exact hExtra.2.2.2.1
    split; · rename_i h; exact (hExtra.2.2.2.2 h.1).1
    split; · rename_i h; exact (hExtra.2.2.2.2 h.1).2
    cases l.view? DY.Literal.Literal.SubF with
    | none => exact DY.Concat.attacker_knows_concat _ _ trN hl hr
    | some _ =>
      cases r.view? DY.Concat.Concat.SubF with
      | none => exact DY.Concat.attacker_knows_concat _ _ trN hl hr
      | some cr =>
        dsimp only; split
        · cases cr.rhs.view? DY.Concat.Concat.SubF with
          | none => exact DY.Concat.attacker_knows_concat _ _ trN hl hr
          | some cp =>
            dsimp only; split
            · split
              · rename_i h; exact (Classical.choose_spec h).2.2
              · exact DY.Concat.attacker_knows_concat _ _ trN hl hr
            · exact DY.Concat.attacker_knows_concat _ _ trN hl hr
        · exact DY.Concat.attacker_knows_concat _ _ trN hl hr
  · intro l r hc; exact (unprojTerm_split_both cfg hExtra hc).1
  · intro l r hc; exact (unprojTerm_split_both cfg hExtra hc).2
  · intro sk h; rw [unprojTerm_dhPk]; exact DY.DiffieHellman.attacker_knows_dhPk _ trN h
  · intro pk sk h1 h2; rw [unprojTerm_dh]; exact DY.DiffieHellman.attacker_knows_dh _ _ trN h1 h2
  · intro s i h1 h2; rw [unprojTerm_kdf]; exact DY.KdfExtract.attacker_knows_kdfExtract _ _ trN h1 h2
  · intro k iv m h1 h2 h3; rw [unprojTerm_sym]; exact DY.SymEnc.attacker_knows_symEnc _ _ _ trN h1 h2 h3
  · intro k iv m h1 h2 h3
    rw [unprojTerm_sym] at h3
    exact DY.SymEnc.attacker_knows_symDec _ _ _ _ trN h1 h2 h3 (DY.SymEnc.symDec_symEnc _ _ _)
  · intro m h; rw [unprojTerm_trunc]; exact DY.Trunc.attacker_knows_trunc8 _ trN h
  · intro k v t h
    rw [unprojTerm_x25519TorsionVariant]
    exact DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ trN ⟨_, v, t, rfl, h⟩
  · intro x h
    rw [unprojTerm_var] at h
    exact DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ trN ⟨_, h, rfl⟩
  · intro sk h
    rw [unprojTerm_kemPk]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemPk.attackerKnowledge _ trN ⟨_, rfl, h⟩
  · intro pk e h1 h2
    change (unprojTerm cfg af ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).AttackerKnows trN
    rw [unprojTerm_kemEncap]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapCipher.attackerKnowledge _ trN ⟨_, _, _, rfl, h1, h2⟩
  · intro pk e h1 h2
    change (unprojTerm cfg af ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).AttackerKnows trN
    rw [unprojTerm_kemSS]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ trN ⟨_, _, _, rfl, h1, h2⟩
  · intro sk e h1 h2
    change (unprojTerm cfg af ({ pk := DY.PQKem.kemPk sk, entropy := e } :
      DY.PQKem.Encap.SubF DY.Bytes).pack).AttackerKnows trN at h2
    rw [unprojTerm_kemEncap, unprojTerm_kemPk] at h2
    change (unprojTerm cfg af ({ pk := DY.PQKem.kemPk sk, entropy := e } :
      DY.PQKem.SharedSecret.SubF DY.Bytes).pack).AttackerKnows trN
    rw [unprojTerm_kemSS, unprojTerm_kemPk]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemDecap.attackerKnowledge _ trN
      ⟨unprojTerm cfg af sk, _, (kemDecap_eq_some_iff.mpr ⟨unprojTerm cfg af e, rfl, rfl⟩).symm, h1, h2⟩
  · intro sk ct h1 h2
    change (unprojTerm cfg af ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).AttackerKnows trN
    rw [unprojTerm_kemRej]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ trN ⟨_, _, rfl, h1, h2⟩
  · intro sk h; rw [unprojTerm_vk]; exact DY.Signature.attacker_knows_vk _ trN h
  · intro sk nonce msg h1 h2 h3
    change (unprojTerm cfg af ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack).AttackerKnows trN
    rw [unprojTerm_sign]; exact DY.Signature.attacker_knows_sign _ _ _ trN h1 h2 h3
  · intro a p h1 h2
    unfold DY.Spqr.spqrInit; rw [unprojTerm_spqrInit]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrInit.attackerKnowledge _ trN ⟨_, _, rfl, h1, h2⟩
  · intro a p i h1 h2 h3
    unfold DY.Spqr.spqrChainKey; rw [unprojTerm_spqrChainKey]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrChainKey.attackerKnowledge _ trN ⟨_, _, _, rfl, h1, h2, h3⟩
  · intro st c h1 h2
    have h0 := congrArg Prod.fst (unprojTerm_spqrSend cfg af st c)
    dsimp only at h0; rw [h0]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendState.attackerKnowledge _ trN ⟨_, _, rfl, h1, h2⟩
  · intro st c h1 h2
    have h0 := congrArg (fun p => p.2.1) (unprojTerm_spqrSend cfg af st c)
    dsimp only at h0; rw [h0]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendKey.attackerKnowledge _ trN ⟨_, _, rfl, h1, h2⟩
  · intro st c h1 h2
    have h0 := congrArg (fun p => p.2.2) (unprojTerm_spqrSend cfg af st c)
    dsimp only at h0; rw [h0]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendMsg.attackerKnowledge _ trN ⟨_, _, rfl, h1, h2⟩
  · intro st m i r hrecv h1 h2
    have hrecv' : DY.Spqr.spqrRecv (unprojTerm cfg af st) (unprojTerm cfg af m) i =
        some (unprojTerm cfg af r.1, unprojTerm cfg af r.2) := by
      rw [← unprojTerm_spqrRecv, hrecv]; rfl
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvState.attackerKnowledge _ trN
      ⟨_, _, i, _, hrecv', rfl, h1, h2⟩
  · intro st m i r hrecv h1 h2
    have hrecv' : DY.Spqr.spqrRecv (unprojTerm cfg af st) (unprojTerm cfg af m) i =
        some (unprojTerm cfg af r.1, unprojTerm cfg af r.2) := by
      rw [← unprojTerm_spqrRecv, hrecv]; rfl
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvKey.attackerKnowledge _ trN
      ⟨_, _, i, _, hrecv', rfl, h1, h2⟩
  · intro x h
    rw [unprojTerm_spqrInit] at h
    exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inl ⟨_, h, Or.inl rfl⟩),
           DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inl ⟨_, h, Or.inr rfl⟩)⟩
  · intro x h
    rw [unprojTerm_spqrSendSt] at h
    exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inl ⟨_, h, Or.inl rfl⟩)),
           DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inl ⟨_, h, Or.inr rfl⟩))⟩
  · intro x h
    rw [unprojTerm_spqrRecvSt] at h
    exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inr ⟨_, h, Or.inl rfl⟩)),
           DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inr ⟨_, h, Or.inr rfl⟩))⟩
  · intro x h1 h2 h3
    rw [unprojTerm_trWire]
    exact DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ trN h1 h2 h3
  · intro x h
    rw [unprojTerm_trWire] at h
    exact DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ trN h

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
