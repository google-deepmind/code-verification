/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLay  -- proof-setup: allow-public-import sLay, aEnc and adm appear in statements
public import Computational.Proofs.ReductionDsl.OpQuerySessBij  -- proof-setup: allow-public-import symOutInv, grpOutInv and spqrOutInv appear in statements
public import Computational.Proofs.IntermediateSpecs.Session.NativeCodecs  -- proof-setup: allow-public-import trusted Session codecs appear in statements

/-!
# Native answer-layout bit bridges for Session primitives and assumption games

**Not trusted.**

Connects `SessLay.sLay` (`layEnc`, `LayOK`, `LayW`) to the trusted native `BitCodec`s of:
1. every `SessOp` primitive answer type (`SessionPrim.instBitCodecSessCod` in `PrimOracle.lean`);
2. the table-free Session assumption-game answer types in `Specifications/Session/NativeCodecs.lean`
   (`Salt32` / `salt32OfV`, `CKA.DDH.State`, `SignalHeader`, `LibsignalMsgPublicPart`,
   `LibsignalCiphertextWithSalt32`, `RatchetSenderState`, `RatchetReceiverState`,
   `FSAEAD.ReceiveResult`, `SM.RecvResult`, and the `cod` families of `extractPtPrfIface`,
   `saltPrfTargetIface`, `wireOtccaTargetIface`, `slotOtccaTargetIface`, `ckaTargetIface`,
   `prngTargetIface`, `fsaeadPubTargetIface`, `fsaeadHeaderIface`);
3. the query/answer pair-codec prefix split `encode ⟨q, a⟩ = encode q ++ encode a` required by
   `QueryGN.queryPrimOKN_loose` on `sessPrimSpec ℓ Pt + W` and summed single-oracle specs.
-/

public section

set_option autoImplicit false

open OracleSpec
open _root_.MainSecurity (BitCodec OracleRangeCodec)
open _root_.ReductionDsl (Ty atomicSig AtomicSymOp AtomicGroupOp AtomicSpqrKemOp PK PtT B
  salt32OfV derivedMsgKeysT wireSignalHdrT wireSignalHdrOfV lpubT lpubOfV wireSaltCtT
  wireSaltCtOfV lctT lctOfV fig8CtT fig8CtOfV fsSendStT fsSendStOfV fsRecvStT fsRecvStOfV
  fsRrT fsRrDec smRrT smRrDec ckaStT ckaStOfV CKATag PRNGTag OTCCATag FSAEADTag)
open _root_.SessionPrim (SessOp SessPrimQuery sessPrimSpec instBitCodecSessCod instBitCodecSymCod
  instBitCodecGrpCod instBitCodecSpqrCod)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.Ratchet (keyToBytesVec32)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart
  LibsignalCiphertextWithSalt32)
open _root_.CryptoGames.LibsignalSession (SignalHeader)

namespace Computational.Proofs.WordRAM.Native.SessAnsBridge

open Computational.Proofs.ReductionDsl.OpQuerySess (symOut symOutInv grpOut grpOutInv spqrOut
  spqrOutInv)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesCost (layWB)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay adm sLay_layEnc sLay_layOK sLay_layWB
  sLay_layW flatMap_bv8_length vector_bv8_length)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-! ## 0. Admissibility implies `NoTbl` -/

omit [BitCodec Pt] in
theorem adm_noTbl : ∀ (t : Ty (atomicSig ℓ Pt)), adm ℓ Pt t = true → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h | .list t, h => adm_noTbl t h
  | .prod t u, h | .sum t u, h => ⟨adm_noTbl t (Bool.and_eq_true_iff.1 h).1, adm_noTbl u (Bool.and_eq_true_iff.1 h).2⟩
  | .tbl _, h => Bool.noConfusion h

/-! ## 1. `SessOp` primitive answer layouts and `layEnc = BitCodec.encode` -/

/-- `SessOp.Cod ℓ Pt o` as an `atomicSig ℓ Pt` type (matching `OpQueryPad.sessCodTy`). -/
@[expose, reducible] def sessCodTy (ℓ : ℕ) (Pt : Type) : SessOp → Ty (atomicSig ℓ Pt)
  | .sym o => AtomicSymOp.cod ℓ Pt o
  | .grp o => AtomicGroupOp.cod ℓ Pt o
  | .spqr o => AtomicSpqrKemOp.cod ℓ Pt o
  | .ptEnc => PK | .ptDec => .opt PtT | .curve _ => .bool | .samplePt => PtT

/-- Conversion from `(sessCodTy ℓ Pt o).denote` to `SessOp.Cod ℓ Pt o`. -/
@[expose] def sessCodIn (ℓ : ℕ) (Pt : Type) : (o : SessOp) → (sessCodTy ℓ Pt o).denote → SessOp.Cod ℓ Pt o
  | .sym o => symOutInv ℓ Pt o | .grp o => grpOutInv ℓ Pt o | .spqr o => spqrOutInv ℓ Pt o
  | .ptEnc | .ptDec | .curve _ | .samplePt => id

/-- Conversion from `SessOp.Cod ℓ Pt o` to `(sessCodTy ℓ Pt o).denote`. -/
@[expose] def sessCodOut (ℓ : ℕ) (Pt : Type) : (o : SessOp) → SessOp.Cod ℓ Pt o → (sessCodTy ℓ Pt o).denote
  | .sym o => symOut ℓ Pt o | .grp o => grpOut ℓ Pt o | .spqr o => spqrOut ℓ Pt o
  | .ptEnc | .ptDec | .curve _ | .samplePt => id

omit [BitCodec Pt] in theorem symCod_adm (o : AtomicSymOp) : adm ℓ Pt (AtomicSymOp.cod ℓ Pt o) = true := by cases o <;> rfl
omit [BitCodec Pt] in theorem grpCod_adm (o : AtomicGroupOp) : adm ℓ Pt (AtomicGroupOp.cod ℓ Pt o) = true := by cases o <;> rfl
omit [BitCodec Pt] in theorem spqrCod_adm (o : AtomicSpqrKemOp) : adm ℓ Pt (AtomicSpqrKemOp.cod ℓ Pt o) = true := by cases o <;> rfl

omit [BitCodec Pt] in
theorem sessCod_adm (o : SessOp) : adm ℓ Pt (sessCodTy ℓ Pt o) = true := by
  rcases o with o | o | o | _ | _ | _ | _
  · exact symCod_adm o
  · exact grpCod_adm o
  · exact spqrCod_adm o
  all_goals rfl

omit [BitCodec Pt] in theorem sessCod_noTbl (o : SessOp) : (sessCodTy ℓ Pt o).NoTbl := adm_noTbl _ (sessCod_adm o)

/-- Structural native layout of the `SessOp` primitive answer type `o`. -/
@[expose] def sessCodLay (ℓ : ℕ) (Pt : Type) (o : SessOp) : Lay (sessCodTy ℓ Pt o) := sLay ℓ Pt _ (sessCod_noTbl o)

omit [BitCodec Pt] in theorem sessCodLay_layW (w : ℕ) (o : SessOp) : LayW w (sessCodLay ℓ Pt o) := sLay_layW w _ (sessCod_noTbl o)

theorem sessCodLay_layOK (hPt : ∀ p : Pt, (BitCodec.encode p).length = 256) (o : SessOp)
    (v : (sessCodTy ℓ Pt o).denote) : LayOK (aEnc ℓ Pt) (sessCodLay ℓ Pt o) v := sLay_layOK hPt _ _ (sessCod_adm o) v

theorem symCod_layEnc (o : AtomicSymOp) (h : (AtomicSymOp.cod ℓ Pt o).NoTbl) (v : (AtomicSymOp.cod ℓ Pt o).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (AtomicSymOp.cod ℓ Pt o) h) v = (instBitCodecSymCod ℓ o).encode (symOutInv ℓ Pt o v) := by
  rw [sLay_layEnc]; cases o <;> rfl

theorem grpCod_layEnc (o : AtomicGroupOp) (h : (AtomicGroupOp.cod ℓ Pt o).NoTbl) (v : (AtomicGroupOp.cod ℓ Pt o).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (AtomicGroupOp.cod ℓ Pt o) h) v = (instBitCodecGrpCod Pt o).encode (grpOutInv ℓ Pt o v) := by
  rw [sLay_layEnc]; cases o <;> rfl

theorem spqrCod_layEnc (o : AtomicSpqrKemOp) (h : (AtomicSpqrKemOp.cod ℓ Pt o).NoTbl) (v : (AtomicSpqrKemOp.cod ℓ Pt o).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (AtomicSpqrKemOp.cod ℓ Pt o) h) v = (instBitCodecSpqrCod o).encode (spqrOutInv ℓ Pt o v) := by
  rw [sLay_layEnc]; cases o <;> rfl

theorem sessCodLay_layEnc (o : SessOp) (v : (sessCodTy ℓ Pt o).denote) :
    layEnc (aEnc ℓ Pt) (sessCodLay ℓ Pt o) v = (instBitCodecSessCod ℓ Pt o).encode (sessCodIn ℓ Pt o v) := by
  rcases o with o | o | o | _ | _ | o | _
  · exact symCod_layEnc o _ v
  · exact grpCod_layEnc o _ v
  · exact spqrCod_layEnc o _ v
  all_goals exact sLay_layEnc _ _ v

/-! ## 2. `Salt32` and `Session/NativeCodecs.lean` value-level `layEnc` bridges -/

private theorem flatMap_bv8_getElem :
    ∀ (l : List (BitVec 8)) (i : ℕ) (hi : i < (l.flatMap BitCodec.encode).length),
      (l.flatMap BitCodec.encode)[i]'hi = (l[i / 8]'(by rw [flatMap_bv8_length] at hi; omega)).getLsbD (i % 8)
  | [], _, hi => by simp at hi
  | b :: tl, i, hi => by
      simp only [List.flatMap_cons] at hi ⊢; have hb : (BitCodec.encode b).length = 8 := encode_bitVec_length b
      by_cases h8 : i < 8
      · rw [List.getElem_append_left (by omega)]
        simp only [show i / 8 = 0 by omega, List.getElem_cons_zero, Nat.mod_eq_of_lt h8]
        exact List.getElem_ofFn ..
      · rw [List.getElem_append_right (by omega)]
        simp only [hb]; rw [flatMap_bv8_getElem tl (i - 8) (by rw [List.length_append, hb] at hi; omega)]
        simp [show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]

omit [BitCodec Pt] in
theorem encode_salt32OfV (x : BitVec 256) : BitCodec.encode (salt32OfV x) = BitCodec.encode x := by
  have hl1 : (BitCodec.encode (salt32OfV x)).length = 256 := vector_bv8_length (salt32OfV x)
  have hl2 : (BitCodec.encode x).length = 256 := encode_bitVec_length x
  refine List.ext_getElem (hl1.trans hl2.symm) fun i hi1 hi2 => ?_
  have hi256 : i < 256 := hl1 ▸ hi1
  have hL : (BitCodec.encode (salt32OfV x))[i]'hi1 = x.getLsbD i := by
    change ((keyToBytes32 x).flatMap BitCodec.encode)[i]'hi1 = x.getLsbD i
    rw [flatMap_bv8_getElem (keyToBytes32 x) i hi1]
    have hk : i % 8 < 8 := by omega
    simp only [keyToBytes32, List.getElem_ofFn, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.div_add_mod]
  have hR : (BitCodec.encode x)[i]'hi2 = x.getLsbD i := by
    have hx0 : BitCodec.encode x = List.ofFn fun (k : Fin 256) => x.getLsbD k.val := rfl
    simp only [hx0, List.getElem_ofFn]
  exact hL.trans hR.symm

theorem sLay_ckaSt_layEnc (h : (ckaStT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ckaStT h) v = BitCodec.encode (ckaStOfV v) := by rw [sLay_layEnc]; rcases v with _ | _ <;> rfl

theorem sLay_wireSignalHdr_layEnc (h : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt wireSignalHdrT h) v = BitCodec.encode (wireSignalHdrOfV v) := by
  rw [sLay_layEnc]; rcases v with ⟨⟨_, _, _, _⟩, _, _⟩
  exact (List.append_assoc _ _ _).trans (congrArg _ ((List.append_assoc _ _ _).trans (congrArg _ (List.append_assoc _ _ _))))

theorem sLay_lpub_layEnc (h : (lpubT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt lpubT h) v = BitCodec.encode (lpubOfV v) := by
  rw [sLay_layEnc]; rcases v with ⟨pn, pqmsg, sv, addrs⟩
  change BitCodec.encode pn ++ (BitCodec.encode pqmsg ++ (BitCodec.encode sv ++ BitCodec.encode addrs)) =
    BitCodec.encode pn ++ (BitCodec.encode pqmsg ++ (BitCodec.encode (salt32OfV sv) ++ BitCodec.encode addrs))
  rw [encode_salt32OfV]

theorem sLay_wireSaltCt_layEnc (h : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt wireSaltCtT h) v = BitCodec.encode (wireSaltCtOfV v) := by
  rw [sLay_layEnc]; rcases v with ⟨ct, sv⟩
  change BitCodec.encode ct ++ BitCodec.encode sv = BitCodec.encode ct ++ BitCodec.encode (salt32OfV sv)
  rw [encode_salt32OfV]

theorem sLay_lct_layEnc (h : (lctT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt lctT h) v = BitCodec.encode (lctOfV v) := by
  rcases v with ⟨_, w⟩; rw [sLay_layEnc]; exact congrArg _ ((sLay_layEnc wireSaltCtT h.2 w).symm.trans (sLay_wireSaltCt_layEnc h.2 w))

theorem sLay_fig8Ct_layEnc (h : (fig8CtT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt fig8CtT h) v = BitCodec.encode (fig8CtOfV v) := by
  rcases v with ⟨_, lc⟩; rw [sLay_layEnc]; exact congrArg _ ((sLay_layEnc lctT h.2 lc).symm.trans (sLay_lct_layEnc h.2 lc))

theorem sLay_fsSendSt_layEnc (h : (fsSendStT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt fsSendStT h) v = BitCodec.encode (fsSendStOfV v) := by rw [sLay_layEnc]; rcases v with ⟨_, _⟩; rfl

theorem sLay_fsRecvSt_layEnc (h : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt fsRecvStT h) v = BitCodec.encode (fsRecvStOfV v) := by rw [sLay_layEnc]; rcases v with ⟨_, _, _⟩; rfl

theorem sLay_opt_map_layEnc {M : Type} [BitCodec M] {msgT : Ty (atomicSig ℓ Pt)} (hm : msgT.NoTbl) (decM : msgT.denote → M)
    (hM : ∀ x, layEnc (aEnc ℓ Pt) (sLay ℓ Pt msgT hm) x = BitCodec.encode (decM x)) :
    ∀ o : Option msgT.denote, layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt msgT) hm) o = BitCodec.encode (o.map decM)
  | none => (sLay_layEnc (.opt msgT) hm none).trans rfl
  | some x => (sLay_layEnc (.opt msgT) hm (some x)).trans
      (congrArg (true :: ·) ((sLay_layEnc msgT hm x).symm.trans (hM x)))

theorem sLay_fsRr_layEnc {M : Type} [BitCodec M] {msgT : Ty (atomicSig ℓ Pt)}
    (h : (fsRrT (ℓ := ℓ) (Pt := Pt) msgT).NoTbl) (decM : msgT.denote → M)
    (hM : ∀ x, layEnc (aEnc ℓ Pt) (sLay ℓ Pt msgT h.2.2) x = BitCodec.encode (decM x)) :
    ∀ v : (fsRrT (ℓ := ℓ) (Pt := Pt) msgT).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (fsRrT msgT) h) v = BitCodec.encode (fsRrDec decM v)
  | .inl () => by rw [sLay_layEnc]; rfl
  | .inr (_, m) => by rw [sLay_layEnc]; exact congrArg (true :: ·) (congrArg _ ((sLay_layEnc (.opt msgT) h.2.2 m).symm.trans (sLay_opt_map_layEnc (msgT := msgT) h.2.2 decM hM m)))

theorem sLay_smRr_layEnc {M : Type} [BitCodec M] {msgT : Ty (atomicSig ℓ Pt)}
    (h : (smRrT (ℓ := ℓ) (Pt := Pt) msgT).NoTbl) (decM : msgT.denote → M)
    (hM : ∀ x, layEnc (aEnc ℓ Pt) (sLay ℓ Pt msgT h.2.2.2) x = BitCodec.encode (decM x)) :
    ∀ v : (smRrT (ℓ := ℓ) (Pt := Pt) msgT).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (smRrT msgT) h) v = BitCodec.encode (smRrDec decM v)
  | .inl () => by rw [sLay_layEnc]; rfl
  | .inr (_, _, m) => by rw [sLay_layEnc]; exact congrArg (true :: ·) (congrArg _ (congrArg _ ((sLay_layEnc (.opt msgT) h.2.2.2 m).symm.trans (sLay_opt_map_layEnc (msgT := msgT) h.2.2.2 decM hM m))))

/-! ## 3. Target-interface `adm` checks and per-tag `layEnc` lemmas -/

omit [BitCodec Pt] in
theorem saltPrfCod_adm : adm ℓ Pt (derivedMsgKeysT (ℓ := ℓ) (Pt := Pt)) = true := rfl

omit [BitCodec Pt] in
theorem wireOtccaCod_adm (g : OTCCATag) :
    adm ℓ Pt ((_root_.ReductionDsl.wireOtccaTargetIface ℓ Pt).cod g) = true := by
  cases g <;> rfl

omit [BitCodec Pt] in
theorem slotOtccaCod_adm (g : OTCCATag) :
    adm ℓ Pt ((_root_.ReductionDsl.slotOtccaTargetIface ℓ Pt).cod g) = true := by
  cases g <;> rfl

omit [BitCodec Pt] in
theorem ckaCod_adm [SampleableType Pt] (g : CKATag) :
    adm ℓ Pt ((_root_.ReductionDsl.ckaTargetIface ℓ Pt).cod g) = true := by
  cases g <;> rfl

omit [BitCodec Pt] in
theorem prngCod_adm [SampleableType Pt] (g : PRNGTag) :
    adm ℓ Pt ((_root_.ReductionDsl.prngTargetIface ℓ Pt).cod g) = true := by
  cases g <;> rfl

omit [BitCodec Pt] in
theorem fsaeadPubCod_adm (g : FSAEADTag) :
    adm ℓ Pt ((_root_.ReductionDsl.fsaeadPubTargetIface ℓ Pt).cod g) = true := by
  cases g <;> rfl

omit [BitCodec Pt] in
theorem fsaeadHeaderCod_adm [SampleableType Pt] (g : FSAEADTag) :
    adm ℓ Pt ((_root_.ReductionDsl.fsaeadHeaderIface ℓ Pt).cod g) = true := by
  cases g <;> rfl

/-! ## 4. Query/answer sigma prefix-split lemmas for `QueryGN` -/

section SigmaSplit

omit [BitCodec Pt] in
/-- Single-oracle pair encoding splits as `encode q ++ encode a`. -/
theorem singleOracleSigma_encode_split {Q R : Type} [BitCodec Q] [BitCodec R] [Inhabited R]
    (q : (Q →ₒ R).Domain) (a : (Q →ₒ R).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q : (Q →ₒ R).Domain, (Q →ₒ R).Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := Q →ₒ R) q).encode a :=
  rfl

omit [BitCodec Pt] in
/-- Summed-oracle pair encoding preserves the `encode q ++ bs` prefix split. -/
theorem addOracleSigma_encode_split {ι₁ ι₂ : Type} {G₁ : OracleSpec ι₁} {G₂ : OracleSpec ι₂}
    [BitCodec G₁.Domain] [BitCodec G₂.Domain]
    [BitCodec (Σ q : G₁.Domain, G₁.Range q)] [BitCodec (Σ q : G₂.Domain, G₂.Range q)]
    [OracleRangeCodec G₁] [OracleRangeCodec G₂]
    (h₁ : ∀ q a, BitCodec.encode (⟨q, a⟩ : Σ q : G₁.Domain, G₁.Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := G₁) q).encode a)
    (h₂ : ∀ q a, BitCodec.encode (⟨q, a⟩ : Σ q : G₂.Domain, G₂.Range q) =
      BitCodec.encode q ++ (OracleRangeCodec.codec (G := G₂) q).encode a) :
    ∀ (q : (G₁ + G₂).Domain) (a : (G₁ + G₂).Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : (G₁ + G₂).Domain, (G₁ + G₂).Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := G₁ + G₂) q).encode a
  | .inl q₁, a₁ => by
      change false :: BitCodec.encode (⟨q₁, a₁⟩ : Σ q : G₁.Domain, G₁.Range q) =
        false :: BitCodec.encode q₁ ++ (OracleRangeCodec.codec (G := G₁) q₁).encode a₁
      rw [h₁ q₁ a₁]
      rfl
  | .inr q₂, a₂ => by
      change true :: BitCodec.encode (⟨q₂, a₂⟩ : Σ q : G₂.Domain, G₂.Range q) =
        true :: BitCodec.encode q₂ ++ (OracleRangeCodec.codec (G := G₂) q₂).encode a₂
      rw [h₂ q₂ a₂]
      rfl

/-- Primitive-query pair encoding in `sessPrimSpec ℓ Pt + W` splits cleanly. -/
theorem sessPrimAdd_encode_inl {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] (p : SessPrimQuery ℓ Pt)
    (a : (sessPrimSpec ℓ Pt).Range p) :
    BitCodec.encode (⟨.inl p, a⟩ :
        Σ q : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q) =
      BitCodec.encode (.inl p : (sessPrimSpec ℓ Pt + W).Domain) ++
        (instBitCodecSessCod ℓ Pt p.1).encode a :=
  rfl

/-- Assumption-query pair encoding in `sessPrimSpec ℓ Pt + W` lifts any `W` split. -/
theorem sessPrimAdd_encode_inr {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] (w : W.Domain) (a : W.Range w) (bs : List Bool)
    (hw : BitCodec.encode (⟨w, a⟩ : Σ q : W.Domain, W.Range q) = BitCodec.encode w ++ bs) :
    BitCodec.encode (⟨.inr w, a⟩ :
        Σ q : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q) =
      BitCodec.encode (.inr w : (sessPrimSpec ℓ Pt + W).Domain) ++ bs := by
  change true :: BitCodec.encode (⟨w, a⟩ : Σ q : W.Domain, W.Range q) =
    true :: BitCodec.encode w ++ bs
  rw [hw]
  rfl

end SigmaSplit

end Computational.Proofs.WordRAM.Native.SessAnsBridge
