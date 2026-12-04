/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqAnsBridge  -- proof-setup: allow-public-import PqIfaceAnsBridge and the 6 PQ answer bridges appear in statements
public import Computational.Proofs.WordRAM.Native.SerI  -- proof-setup: allow-public-import NSerI, nwSerCode, SerKeepN appear in statements
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import SmallP appears in statements
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles  -- proof-setup: allow-public-import PrimW appears in statements
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import QueryCode, QueryW, QueryL, QueryR appear in statements

/-!
# Native query serializers (`SerFOK` + `PrimOKC` + `SmallP` / `QueryW` / `QueryL`) for all 6 PQXDH interfaces

**Not trusted.**

Completes the native query/answer compiler bridge for all six PQXDH reduction interfaces
(`pqPrimIface`, `pqSigAndDdhIface`, `pqAuthPrimIface`, `pqAuthSigAndDdhIface`, `pqPrfMkIface`,
`pqPrfHmacIface`) on `RAMMacros.none`:

1. **`SmallP` & `PrimW` assembly helpers (§1)**:
   * `sp_qSeg3N`, `primW_codeQueryN` (native counterpart of `CodeSizeCompHoles.primW_codeQuery`).
   * `SmallP N` lemmas for `SerI` (`wrConstSeq`, `navCode`, `wrBlob`, `nwSerCode`) and for
     `PqAnsBridge.desCode` on all `layPbSmall` codomains (`8 ≤ N`, `w ≤ N`), plus uniform length cap
     `B.desLen w hw g ≤ 310`.
2. **Structural flat-domain serializer `flatSer` (§2)**:
   * Generic over any `SigCodec S` and `tyFlat t`: `flatSer h13 t h π : NSerI w sEnc lenR t π` with
     `bits v = (t.bitCodec _).encode v`, `SmallP N` at bounded offsets, static length bound
     `tyNodes t * (2 * (π.length + tyNodes t) + 53)`, and linear step bound
     `48 * (t.wordEnc w v).length * w + tyNodes t * (2 * (π.length + tyNodes t) + 20)` on `NoNatTbl`.
3. **32-byte effective HKDF salt serializer `effSalt32Ser` (§3)**:
   * Native `NSerI w sEnc lenR (.opt (PB s)) []` (`6 ≤ w`) for `pqPrfMkIface`'s `.inr s`
     (`msgKeyPrfOracle`), emitting the exact 256-bit `PrfMsgKeysQuery` payload
     `(effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode` for both `none` (`0^32`) and
     `some bytes` (`fit32 bytes`), using constants `≤ 8` (`SmallP N` under `8 ≤ N`) in `285`
     instructions and `≤ 6800` steps.
4. **All 19 `PrimQuery` tags, challenger arms, and `PqIfaceQuerySer` for all 6 interfaces (§4–§5)**:
   * `ptagDomSer`, `fmTagDomSer`, `authPTagDomSer`, and `PqIfaceQuerySer B w` pairing with every
     `B : PqIfaceAnsBridge I W` to discharge `SerFOK` (directly against `BitCodec.encode (B.toQ g x)`,
     polymorphic in `spec` and `M`), `PrimOKC` (`primOKC`), `QueryW`, `QueryL`,
     `QueryR`, and linear `XQ` bounds across all 6 PQXDH interfaces.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond RAMBinOp Fits wordsFor
  packBits)
open ReductionDsl (Sig Ty Ops Comp Iface SigCodec AtomicSort pqAtomicSig PTag pqPrimIface
  pqSigAndDdhIface)
open SignalPqxdh (Bytes PrimQuery primSpec SigQuery DdhQuery sigAndDdhSpec PrfMsgKeysQuery
  prfMsgKeysSpec PrfHmacQuery prfHmacSpec effectiveHkdfSaltBytes)
open SignalPqxdh.NativeCodecs (instBitCodecMessageKeys instBitCodecPrimQuery
  instBitCodecPrimSigma instBitCodecSigQuery instBitCodecSigSigma instBitCodecDdhSigma
  instBitCodecPrfMsgKeysQuery instBitCodecPrfMsgKeysSigma instBitCodecPrfHmacQuery
  instBitCodecPrfHmacSigma)
open SignalPqxdh.Costed (msgKeysT msgKeysOfV FirstMsgPTag AuthPTag pqAuthPrimIface sigAndDdhOracle
  saltKeyEnc msgKeyPrfOracle hmacPrfOracle pqAuthSigAndDdhIface pqPrfMkIface pqPrfHmacIface)

namespace Computational.Proofs.WordRAM.Native.PqQuerySer

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.QueryG (qSeg1 regD regQ writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N codeQueryN)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_qSeg1 sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW QueryL QueryR)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_ite_true
  det_ite_false det_loop QFree QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono navStep navSteps navCode navCode_length_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param DetB.len_eq iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desProdP1 desProdP2 desRestoreR
  desOptArmP desSumArmP)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.DslWordCodecProofs (le_wordsFor_mul packBits_length)
open Computational.Proofs.WordRAM.Native.Layout (Lay Frame layEnc)
open Computational.Proofs.WordRAM.Native.Code (loopC rdBit rdFix cpBit cpN cpFrame cpFrameLen
  baseFin rdBase putBit putD wrConst blobLen wrBlob putBit_length wrConst_length wrBlob_length
  rdFix_length cpBit_length cpN_length cpFrame_length rdBase_length loopC_length)
open Computational.Proofs.WordRAM.Native.DesI (ndesUnit ndesBool ndesBase)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd ndesOpt ndesOptCode ndesSum ndesSumCode)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwP nwCode)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD NoListLay layMaxK layDesLenN
  ndes_len_eq_layDesLenN sp_rdBase sp_ndes_noList sp_nwCode_noList)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPost)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne loopC_parts WrInv wrInv_init wrPost_of_inv
  wrBit_det wrConst_det rdBitN_data rdBitN_safe_of wordsFor_lt)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq wrConstSeq_length qfree_wrConst
  NSerPre NSerI nserPrefixed nserUnit nserBool nserNat nserBase nserProd nserOpt nserSum
  nwSerPre nwSerPost nwSerCode SerKeepN serKeepN_regFp_regQ nwSer_serFOK_of)
open Computational.Proofs.WordRAM.Native.PqLay (uint8_encode_length bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (sEnc_eq_aEnc PqIfaceAnsBridge
  pqPrimAnsBridge pqSigDdhAnsBridge pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge pqPrfMkAnsBridge
  pqPrfHmacAnsBridge)

/-! ## 1. `SmallP N`, `primW_codeQueryN`, and `PqAnsBridge.desCode` code-size bounds -/

section SmallPieces

theorem sp_qSeg3N {N : Nat} : SmallP N qSeg3N := by
  simp [qSeg3N, SmallP, SmallF]

/-- Native counterpart of `CodeSizeCompHoles.primW_codeQuery` for `QueryGN.codeQueryN`. -/
theorem primW_codeQueryN {N lS lG lD : Nat} {serC guardC desC : Nat → List (RAMInstr numRegs)}
    (hS : ∀ o, o + lS ≤ N → (serC o).length = lS ∧ SmallP N (serC o))
    (hG : ∀ o, o + lG ≤ N → (guardC o).length = lG ∧ SmallP N (guardC o))
    (hD : ∀ o, o + lD ≤ N → (desC o).length = lD ∧ SmallP N (desC o)) :
    PrimW N (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1 := by
  intro offs dst o ho hd hl
  obtain ⟨hlS, hsS⟩ := hS (o + 4) (by omega)
  obtain ⟨hlG, hsG⟩ := hG (o + 4 + lS + 1) (by omega)
  obtain ⟨hlD, hsD⟩ := hD (o + 4 + lS + 1 + lG + 4) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [codeQueryN, qSeg1, qSeg3N, loadSlot, storeSlot, List.length_append,
      List.length_cons, List.length_nil, hlS, hlG, hlD]
    omega
  · simp only [codeQueryN, smallP_append]
    refine ⟨⟨⟨⟨⟨⟨sp_qSeg1 ho, hsS⟩, ?_⟩, hsG⟩, sp_qSeg3N⟩, hsD⟩,
      sp_storeSlot_regX (by omega)⟩
    simp [SmallP, SmallF]

theorem sp_iteC {N o lE lT : Nat} {cnd : RAMCond numRegs}
    {E T : Nat → List (RAMInstr numRegs)}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT)
    (ho : o + (lE + 2 + lT) ≤ N)
    (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) :
    SmallP N (iteC cnd o E T) := by
  change SmallP N (.branch cnd (o + (E (o + 1)).length + 2) :: (E (o + 1) ++
    .jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length)) ::
    T (o + (E (o + 1)).length + 2)))
  rw [hEl, hTl]
  refine ⟨by simp [SmallF]; omega, ?_⟩
  rw [smallP_append]
  exact ⟨hE, by simp [SmallF]; omega, hT⟩

theorem sp_loopC {N o lB : Nat} {cnd : RAMCond numRegs} {B : Nat → List (RAMInstr numRegs)}
    (hBl : (B (o + 1)).length = lB) (ho : o + (lB + 2) ≤ N)
    (hB : SmallP N (B (o + 1))) : SmallP N (loopC cnd o B) := by
  unfold loopC
  rw [hBl]
  simp only [SmallP, SmallF, smallP_append, and_true]
  exact ⟨by omega, hB, by omega⟩

theorem sp_navSteps (N : Nat) : ∀ π : List Bool, SmallP N (navSteps π)
  | [] => trivial
  | false :: π => by
      change SmallP N (navStep false ++ navSteps π)
      rw [smallP_append]
      exact ⟨by simp [navStep, SmallP, SmallF], sp_navSteps N π⟩
  | true :: π => by
      change SmallP N (navStep true ++ navSteps π)
      rw [smallP_append]
      exact ⟨by simp [navStep, SmallP, SmallF], sp_navSteps N π⟩

theorem sp_navCode (N : Nat) (π : List Bool) : SmallP N (navCode π) :=
  ⟨trivial, sp_navSteps N π⟩

theorem sp_rdBit (N : Nat) (rb rc : Fin numRegs) : SmallP N (rdBit rb rc) := by
  simp [rdBit, SmallP, SmallF]

theorem sp_putBit {N o : Nat} (rb rk : Fin numRegs) (e : Bool)
    (ho : o + ((if e then 1 else 0) + 11) ≤ N) : SmallP N (putBit rb rk e o) := by
  cases e <;>
    { simp [putBit, iteC, SmallP, SmallF] at ho ⊢
      omega }

theorem sp_wrConst {N o : Nat} (lenR : Fin numRegs) (b : Bool) (ho : o + 12 ≤ N) :
    SmallP N (wrConst lenR b o) :=
  ⟨trivial, sp_putBit rC lenR false (by simpa using ho)⟩

theorem sp_wrConstSeq {N : Nat} (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), o + 12 * bs.length ≤ N → SmallP N (wrConstSeq lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [List.length_cons] at ho
      simp only [wrConstSeq, smallP_append]
      exact ⟨sp_wrConst lenR b (by omega), sp_wrConstSeq lenR bs (o + 12) (by omega)⟩

theorem sp_wrBlob {N o : Nat} (lenR : Fin numRegs) (ho : o + 27 ≤ N) :
    SmallP N (wrBlob lenR o) := by
  unfold wrBlob
  simp only [smallP_append]
  refine ⟨⟨by simp [SmallP, SmallF], by simp [blobLen, SmallP, SmallF]⟩, ?_⟩
  refine sp_loopC (lB := 21) (by simp [putBit_length, blobLen]) (by omega) ?_
  simp only [smallP_append]
  exact ⟨⟨sp_rdBit N rN rSB, sp_putBit rC lenR false (by simpa using by omega)⟩,
    by simp [blobLen, SmallP, SmallF]⟩

theorem sp_wrNat {N o : Nat} (lenR : Fin numRegs) (ho : o + 51 ≤ N) :
    SmallP N (Code.wrNat lenR o) := by
  unfold Code.wrNat
  dsimp only
  simp only [smallP_append]
  refine ⟨?_, ?_, ?_⟩
  · refine sp_loopC (lB := 25) (by simp [wrConst_length, putBit_length]) (by omega) ?_
    simp only [smallP_append]
    refine ⟨⟨sp_wrConst lenR true (by omega), ?_⟩, by simp [SmallP, SmallF]⟩
    exact ⟨trivial, sp_putBit rC lenR false (by simpa using by omega)⟩
  · exact sp_wrConst lenR false (by simp [wrConst_length, putBit_length]; omega)
  · exact sp_wrConst lenR false (by simp [wrConst_length, putBit_length]; omega)

theorem sp_nwSerCode {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (5 + S0.len + 5) ≤ N)
    (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (nwSerCode S0 src o) := by
  unfold nwSerCode
  simp only [smallP_append]
  refine ⟨?_, hS, by simp [nwSerPost, SmallP, SmallF]⟩
  simp only [nwSerPre, SmallP, SmallF, true_and, and_true]
  omega

/-- Layouts built from `.unit`, `.bool`, `.base _ (.listFixed 8)` (`pbLay`), `.opt`, `.prod`,
and `.sum`. Every PQXDH codomain layout has this shape. -/
@[expose] def layPbSmall {S : Sig} : {t : Ty S} → Lay t → Bool
  | _, .unit => true
  | _, .bool => true
  | _, .base _ (.listFixed 8) => true
  | _, .base _ _ => false
  | _, .opt L => layPbSmall L
  | _, .prod L M => layPbSmall L && layPbSmall M
  | _, .sum L M => layPbSmall L && layPbSmall M
  | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => false

/-- Static instruction count `(ndes w enc hw L hL).len` on `layPbSmall` layouts (independent of
`w` and `hw`). -/
@[expose] def layDesLen {S : Sig} : {t : Ty S} → Lay t → Nat
  | _, .unit => 1
  | _, .bool => 17
  | _, .base _ fr => (cpFrameLen fr + 8) + 1
  | _, .opt L => 16 + ((5 + (layDesLen L + 2)) + 2 + 1)
  | _, .prod L M => 6 + (layDesLen L + (1 + (layDesLen M + 2)))
  | _, .sum L M => 16 + ((7 + (layDesLen M + 2)) + 2 + (7 + (layDesLen L + 2)))
  | _, .nat => 49
  | _, .natFix _ => 17
  | _, .list _ | _, .tag _ => 0

private theorem layPbSmall_props {S : Sig} : ∀ {t : Ty S} (L : Lay t),
    layPbSmall L = true → NoListLay L = true ∧ layMaxK L ≤ 8 ∧ layDesLen L = layDesLenN L
  | _, .unit, _ | _, .bool, _ => ⟨rfl, by simp [layMaxK], rfl⟩
  | _, .base _ fr, h => by
      cases fr with
      | listFixed k =>
          match k with
          | 8 => exact ⟨rfl, by simp [layMaxK, DesSlope.frameMaxK], rfl⟩
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 9 => cases h
      | _ => cases h
  | _, .opt L, h => by
      have ⟨hn, hk, hl⟩ := layPbSmall_props L h
      exact ⟨hn, by simp [layMaxK]; omega, by simp [layDesLen, layDesLenN, hl]⟩
  | _, .prod L M, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      have ⟨hn1, hk1, hl1⟩ := layPbSmall_props L h1; have ⟨hn2, hk2, hl2⟩ := layPbSmall_props M h2
      exact ⟨by simp [NoListLay, hn1, hn2], by simp [layMaxK]; omega, by simp [layDesLen, layDesLenN, hl1, hl2]⟩
  | _, .sum L M, h => by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      have ⟨hn1, hk1, hl1⟩ := layPbSmall_props L h1; have ⟨hn2, hk2, hl2⟩ := layPbSmall_props M h2
      exact ⟨by simp [NoListLay, hn1, hn2], by simp [layMaxK]; omega, by simp [layDesLen, layDesLenN, hl1, hl2]⟩
  | _, .nat, h | _, .natFix _, h | _, .list _, h | _, .tag _, h => Bool.noConfusion h

theorem ndes_len_eq_layDesLen {S : Sig} {w : Nat} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S} (L : Lay t) (hL : LayW w L),
      layPbSmall L = true → (ndes w enc hw L hL).len = layDesLen L := fun L hL h => by
  have ⟨hn, _, hl⟩ := layPbSmall_props L h; rw [hl]; exact ndes_len_eq_layDesLenN enc hw L hL hn

theorem sp_rdFix {N k o : Nat} (hk : k ≤ N) (ho : o + 16 ≤ N) : SmallP N (rdFix k o) := by
  unfold rdFix; simp only [smallP_append]
  exact ⟨by simp [SmallP, SmallF]; omega, sp_loopC (lB := 11) (by simp) (by omega)
    (by simp only [smallP_append]; exact ⟨sp_rdBit N rC rSB, by simp [SmallP, SmallF]⟩)⟩

theorem sp_cpN {N o : Nat} (ho : o + 23 ≤ N) : SmallP N (cpN o) :=
  sp_loopC (lB := 21) (by simp [cpBit_length]) (by omega) (by
    simp only [smallP_append, cpBit]
    exact ⟨⟨sp_rdBit N rC rSB, sp_putBit regHp rI true (by simpa using by omega)⟩, by simp [SmallP, SmallF]⟩)

theorem sp_rdBase_listFixed8 {N o : Nat} (h8 : 8 ≤ N) (ho : o + 76 ≤ N) :
    SmallP N (rdBase (.listFixed 8) o) := sp_rdBase (.listFixed 8) o h8 ho

theorem sp_ndes_pb {S : Sig} {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) (h8 : 8 ≤ N) :
    ∀ {t : Ty S} (L : Lay t) (hL : LayW w L), layPbSmall L = true →
      ∀ o, o + (ndes w enc hw L hL).len ≤ N → SmallP N ((ndes w enc hw L hL).code o) :=
  fun L hL h o ho => by
    have ⟨hn, hk, _⟩ := layPbSmall_props L h
    exact sp_ndes_noList enc hw (by omega) L hL hn (le_trans hk h8) o ho

theorem sp_nwCode_pb {S : Sig} {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) (h8 : 8 ≤ N) (hwN : w ≤ N) {t : Ty S} (L : Lay t) (hL : LayW w L)
    (hpb : layPbSmall L = true) (inp off dstR : Fin numRegs) (o : Nat)
    (ho : o + (8 + (ndes w enc hw L hL).len + 1) ≤ N) :
    SmallP N (nwCode (ndes w enc hw L hL) inp off dstR o) := by
  have ⟨hn, hk, _⟩ := layPbSmall_props L hpb
  rw [ndes_len_eq_layDesLenN enc hw L hL hn] at ho
  exact sp_nwCode_noList enc hw hwN L hL hn (le_trans hk h8) inp off dstR o ho

end SmallPieces

/-! ## 2. Structural flat-type serializer `flatSer` (`Ty.bitCodec` bits + linear cost) -/

section FlatSer

theorem noTbl_of_tyFlat {S : Sig} : ∀ (t : Ty S), tyFlat t → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => noTbl_of_tyFlat t h
  | .prod t u, h => ⟨noTbl_of_tyFlat t h.1, noTbl_of_tyFlat u h.2⟩
  | .sum t u, h => ⟨noTbl_of_tyFlat t h.1, noTbl_of_tyFlat u h.2⟩
  | .list _, h | .tbl _, h => h.elim

theorem tyNodes_pos {S : Sig} : ∀ (t : Ty S), 1 ≤ tyNodes t
  | .base _ | .unit | .bool | .nat => le_rfl
  | .opt t | .list t | .tbl t => by simp [tyNodes]
  | .prod t u | .sum t u => by simp [tyNodes]

/-- Structural native bit-stream serializer for any `tyFlat` type over `SigCodec S`. -/
@[expose] def flatSer {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    (t : Ty S) → tyFlat t → (π : List Bool) → NSerI w sEnc lenR t π
  | .base b, _, π => nserBase h13 b π
  | .unit, _, π => nserUnit π
  | .bool, _, π => nserBool h13 π
  | .nat, _, π => nserNat h13 π
  | .opt t, h, π => nserOpt h13 (flatSer h13 t h (π ++ [false]))
  | .prod t u, h, π =>
      nserProd h13 (flatSer h13 t h.1 (π ++ [false])) (flatSer h13 u h.2 (π ++ [true]))
  | .sum t u, h, π =>
      nserSum h13 (flatSer h13 t h.1 (π ++ [true])) (flatSer h13 u h.2 (π ++ [true]))
  | .list _, h, _ => h.elim
  | .tbl _, h, _ => h.elim

/-- `flatSer` emits the exact structural `Ty.bitCodec` bits. -/
theorem flatSer_bits {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).bits v = (t.bitCodec (noTbl_of_tyFlat t h)).encode v
  | .base _, _, _, _ | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ | .opt _, _, _, none => rfl
  | .opt t, h, π, some a => congrArg (true :: ·) (flatSer_bits h13 t h (π ++ [false]) a)
  | .prod t u, h, π, v => congrArg₂ (· ++ ·) (flatSer_bits h13 t h.1 (π ++ [false]) v.1) (flatSer_bits h13 u h.2 (π ++ [true]) v.2)
  | .sum t _, h, π, .inl a => congrArg (false :: ·) (flatSer_bits h13 t h.1 (π ++ [true]) a)
  | .sum _ u, h, π, .inr b => congrArg (true :: ·) (flatSer_bits h13 u h.2 (π ++ [true]) b)
  | .list _, h, _, _ | .tbl _, h, _, _ => h.elim

/-- Static instruction count bound for `flatSer`. -/
theorem flatSer_len_le {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t) (π : List Bool),
      (flatSer (w := w) h13 t h π).len ≤ tyNodes t * (2 * (π.length + tyNodes t) + 53)
  | .unit, _, _ => by simp [flatSer, nserUnit]
  | .bool, _, π => by have := navCode_length_le π; simp only [flatSer, nserBool, tyNodes]; omega
  | .nat, _, π => by have := navCode_length_le π; simp only [flatSer, nserNat, tyNodes]; omega
  | .base _, _, π => by have := navCode_length_le π; simp only [flatSer, nserBase, tyNodes]; omega
  | .opt t, h, π => by
      have hn := navCode_length_le π; have ih := flatSer_len_le (w := w) h13 t h (π ++ [false])
      simp only [List.length_append, List.length_singleton] at ih
      simp only [flatSer, nserOpt, tyNodes]; nlinarith [ih, hn, tyNodes_pos t]
  | .prod t u, h, π => by
      have ih1 := flatSer_len_le (w := w) h13 t h.1 (π ++ [false])
      have ih2 := flatSer_len_le (w := w) h13 u h.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [flatSer, nserProd, tyNodes]; nlinarith [ih1, ih2, tyNodes_pos t, tyNodes_pos u]
  | .sum t u, h, π => by
      have hn := navCode_length_le π
      have ih1 := flatSer_len_le (w := w) h13 t h.1 (π ++ [true])
      have ih2 := flatSer_len_le (w := w) h13 u h.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [flatSer, nserSum, tyNodes]; nlinarith [ih1, ih2, hn, tyNodes_pos t, tyNodes_pos u]
  | .list _, h, _ | .tbl _, h, _ => h.elim

/-- Every `flatSer` block is `SmallP N` at bounded instruction offsets (uses no constants `> 0`). -/
theorem sp_flatSer {S : Sig} [SigCodec S] {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t) (π : List Bool) (o : Nat),
      o + (flatSer (w := w) h13 t h π).len ≤ N →
      SmallP N ((flatSer (w := w) h13 t h π).code o)
  | .unit, _, _, _, _ => trivial
  | .bool, _, π, _, ho => by simp only [flatSer, nserBool, smallP_append] at ho ⊢; exact ⟨sp_navCode N π, trivial, sp_putBit rC lenR false (by simpa using by omega)⟩
  | .nat, _, π, _, ho => by simp only [flatSer, nserNat, smallP_append] at ho ⊢; exact ⟨sp_navCode N π, trivial, sp_wrNat lenR (by omega)⟩
  | .base _, _, π, _, ho => by simp only [flatSer, nserBase, smallP_append] at ho ⊢; exact ⟨sp_navCode N π, trivial, sp_wrBlob lenR (by omega)⟩
  | .opt t, h, π, _, ho => by
      dsimp only [flatSer, nserOpt] at ho ⊢; rw [smallP_append]
      exact ⟨sp_navCode N π, sp_iteC (lE := 12 + (flatSer (w := w) h13 t h (π ++ [false])).len) (lT := 12)
        (by simp [wrConst_length, (flatSer h13 t h _).code_length]) (wrConst_length _ _ _) (by omega)
        (by rw [smallP_append]; exact ⟨sp_wrConst lenR true (by omega), sp_flatSer h13 t h _ _ (by omega)⟩)
        (sp_wrConst lenR false (by omega))⟩
  | .prod t u, h, π, o, ho => by
      dsimp only [flatSer, nserProd] at ho ⊢; rw [smallP_append]
      exact ⟨sp_flatSer h13 t h.1 _ o (by omega), sp_flatSer h13 u h.2 _ _ (by omega)⟩
  | .sum t u, h, π, _, ho => by
      dsimp only [flatSer, nserSum] at ho ⊢; rw [smallP_append]
      exact ⟨sp_navCode N π, trivial, sp_iteC
        (lE := 12 + (flatSer (w := w) h13 u h.2 (π ++ [true])).len)
        (lT := 12 + (flatSer (w := w) h13 t h.1 (π ++ [true])).len)
        (by simp [wrConst_length, (flatSer h13 u h.2 _).code_length])
        (by simp [wrConst_length, (flatSer h13 t h.1 _).code_length]) (by omega)
        (by rw [smallP_append]; exact ⟨sp_wrConst lenR true (by omega), sp_flatSer h13 u h.2 _ _ (by omega)⟩)
        (by rw [smallP_append]; exact ⟨sp_wrConst lenR false (by omega), sp_flatSer h13 t h.1 _ _ (by omega)⟩)⟩
  | .list _, h, _, _, _ | .tbl _, h, _, _, _ => h.elim

/-- Tight bit-linear runtime bound (`24 * |bits|`) for `flatSer` on any `tyFlat` + `NoNatTbl` type. -/
theorem flatSer_time_bits_noNat_le' {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t), NoNatTbl t → ∀ (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        24 * ((flatSer (w := w) h13 t h π).bits v).length +
          tyNodes t * (2 * (π.length + tyNodes t) + 20)
  | .unit, _, _, _, _ => by simp [flatSer, nserUnit]
  | .bool, _, _, π, _ => by have := navCode_length_le π; simp only [flatSer, nserBool, tyNodes, List.length_singleton]; omega
  | .nat, _, hno, _, _ => hno.elim
  | .base _, _, _, π, _ => by have := navCode_length_le π; simp only [flatSer, nserBase, tyNodes]; omega
  | .opt _, _, _, π, none => by have := navCode_length_le π; simp only [flatSer, nserOpt, tyNodes, List.length_singleton]; nlinarith
  | .opt t, h, hno, π, some a => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_noNat_le' (w := w) h13 t h hno (π ++ [false]) a
      simp only [List.length_append, List.length_singleton] at ih
      simp only [flatSer, nserOpt, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t]
  | .prod t u, h, hno, π, v => by
      have ih1 := flatSer_time_bits_noNat_le' (w := w) h13 t h.1 hno.1 (π ++ [false]) v.1
      have ih2 := flatSer_time_bits_noNat_le' (w := w) h13 u h.2 hno.2 (π ++ [true]) v.2
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [flatSer, nserProd, List.length_append, tyNodes]; nlinarith [ih1, ih2, tyNodes_pos t, tyNodes_pos u]
  | .sum t u, h, hno, π, .inl a => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_noNat_le' (w := w) h13 t h.1 hno.1 (π ++ [true]) a
      simp only [List.length_append, List.length_singleton] at ih
      simp only [flatSer, nserSum, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t, tyNodes_pos u]
  | .sum t u, h, hno, π, .inr b => by
      have hn := navCode_length_le π; have ih := flatSer_time_bits_noNat_le' (w := w) h13 u h.2 hno.2 (π ++ [true]) b
      simp only [List.length_append, List.length_singleton] at ih
      simp only [flatSer, nserSum, List.length_cons, tyNodes]; nlinarith [ih, hn, tyNodes_pos t, tyNodes_pos u]
  | .list _, h, _, _, _ | .tbl _, h, _, _, _ => h.elim

private theorem flatSer_bits_len_le_wordEnc {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t), NoNatTbl t → ∀ (π : List Bool) (v : t.denote),
      ((flatSer (w := w) h13 t h π).bits v).length ≤ (t.wordEnc w v).length * w
  | .unit, _, _, _, _ => by simp [flatSer, nserUnit]
  | .bool, _, _, _, _ | .opt _, _, _, _, none => by
      simp [flatSer, nserBool, nserOpt, ReductionDsl.Ty.wordEnc]; omega
  | .nat, _, hno, _, _ => hno.elim
  | .base b, _, _, _, v => by
      have := le_wordsFor_mul hw ((ReductionDsl.SigCodec.codec b).encode v).length
      simp only [flatSer, nserBase, ReductionDsl.Ty.wordEnc, List.length_cons, packBits_length hw,
        sEnc, Nat.add_mul, Nat.one_mul]; omega
  | .opt t, h, hno, π, some a => by
      have := flatSer_bits_len_le_wordEnc hw h13 t h hno (π ++ [false]) a
      simp only [flatSer, nserOpt, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | .prod t u, h, hno, π, v => by
      have := flatSer_bits_len_le_wordEnc hw h13 t h.1 hno.1 (π ++ [false]) v.1
      have := flatSer_bits_len_le_wordEnc hw h13 u h.2 hno.2 (π ++ [true]) v.2
      simp only [flatSer, nserProd, ReductionDsl.Ty.wordEnc, List.length_append, Nat.add_mul]; omega
  | .sum t _, h, hno, π, .inl a => by
      have := flatSer_bits_len_le_wordEnc hw h13 t h.1 hno.1 (π ++ [true]) a
      simp only [flatSer, nserSum, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | .sum _ u, h, hno, π, .inr b => by
      have := flatSer_bits_len_le_wordEnc hw h13 u h.2 hno.2 (π ++ [true]) b
      simp only [flatSer, nserSum, ReductionDsl.Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  | .list _, h, _, _, _ | .tbl _, h, _, _, _ => h.elim

/-- Linear runtime bound for `flatSer` on any `tyFlat` + `NoNatTbl` type (`0 < w`). -/
theorem flatSer_time_le {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (t : Ty S) (h : tyFlat t) (hno : NoNatTbl t) (π : List Bool)
    (v : t.denote) :
    (flatSer (w := w) h13 t h π).time v ≤
      48 * (t.wordEnc w v).length * w + tyNodes t * (2 * (π.length + tyNodes t) + 20) := by
  have ht := flatSer_time_bits_noNat_le' (w := w) h13 t h hno π v
  have hb := flatSer_bits_len_le_wordEnc hw h13 t h hno π v
  nlinarith


end FlatSer

/-! ## 3. 32-byte effective HKDF salt serializer `effSalt32Ser` (`pqPrfMkIface` `.inr s`) -/

section EffSaltSer

/-- `k`-th byte (`0 ≤ k < 32`) of `effectiveHkdfSaltBytes salt?`. -/
@[expose] def effByte (salt? : Option Bytes) (k : Nat) : UInt8 :=
  match salt? with
  | none => 0
  | some bytes => bytes.getD k 0

/-- Concatenated bit encodings of the first `n` effective salt bytes. -/
@[expose] def effPrefixBits (salt? : Option Bytes) : Nat → List Bool
  | 0 => []
  | k + 1 => effPrefixBits salt? k ++ BitCodec.encode (effByte salt? k)

theorem effPrefixBits_length (salt? : Option Bytes) :
    ∀ k : Nat, (effPrefixBits salt? k).length = 8 * k
  | 0 => rfl
  | k + 1 => by
      simp only [effPrefixBits, List.length_append, effPrefixBits_length salt? k,
        uint8_encode_length]
      omega

private theorem range_map_flatMap_encode (salt? : Option Bytes) :
    ∀ n : Nat, ((List.range n).map (effByte salt?)).flatMap BitCodec.encode = effPrefixBits salt? n
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.flatMap_append,
        range_map_flatMap_encode salt? n]
      simp [effPrefixBits]

private theorem effSalt_toList_eq_range (salt? : Option Bytes) :
    (effectiveHkdfSaltBytes salt?).toList = (List.range 32).map (effByte salt?) := by
  apply List.ext_getElem
  · rw [(effectiveHkdfSaltBytes salt?).toList_length, List.length_map, List.length_range]
  · intro i hi1 hi2
    have hi32 : i < 32 := by
      rw [(effectiveHkdfSaltBytes salt?).toList_length] at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_range]
    cases salt? with
    | none =>
        have hl : (effectiveHkdfSaltBytes none).toList = List.replicate 32 (0 : UInt8) := rfl
        simp only [hl, effByte, List.getElem_replicate]
    | some bytes =>
        have hl : (effectiveHkdfSaltBytes (some bytes)).toList =
            bytes.take 32 ++ List.replicate (32 - bytes.length) (0 : UInt8) := rfl
        simp only [hl, effByte] at hi1 ⊢
        by_cases hb : i < bytes.length
        · have htake : i < (bytes.take 32).length := by simp [hb, hi32]
          rw [List.getElem_append_left htake, List.getElem_take,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
          rfl
        · have htake : (bytes.take 32).length ≤ i := by simp; omega
          rw [List.getElem_append_right htake, List.getElem_replicate,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl

/-- **`effPrefixBits salt? 32` is the exact bit encoding of `effectiveHkdfSaltBytes salt?`.** -/
theorem effPrefixBits_32_eq (salt? : Option Bytes) :
    effPrefixBits salt? 32 = (effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode := by
  rw [effSalt_toList_eq_range, range_map_flatMap_encode]

private theorem uint8_zero_encode : BitCodec.encode (0 : UInt8) = List.replicate 8 false := by
  decide

/-- Dropping `9 * k` bits from `BitCodec.encode bytes` (`k ≤ bytes.length`) leaves
`BitCodec.encode (bytes.drop k)`. -/
theorem bytes_encode_drop : ∀ (bytes : List UInt8) (k : Nat), k ≤ bytes.length →
    (BitCodec.encode bytes).drop (9 * k) = BitCodec.encode (bytes.drop k)
  | _, 0, _ => rfl
  | [], k + 1, hk => by simp at hk
  | b :: tl, k + 1, hk => by
      have hb : BitCodec.encode (b :: tl) = (true :: BitCodec.encode b) ++ BitCodec.encode tl := rfl
      have hl : (true :: BitCodec.encode b).length = 9 := by
        rw [List.length_cons, uint8_encode_length]
      rw [hb, show 9 * (k + 1) = (true :: BitCodec.encode b).length + 9 * k by rw [hl]; omega,
        List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append]
      simp only [Nat.add_sub_cancel_left, List.drop_succ_cons]
      exact bytes_encode_drop tl k (by simp at hk; omega)

theorem bytes_encode_flag (bytes : List UInt8) {k : Nat} (hk : k ≤ bytes.length) :
    9 * k < (BitCodec.encode bytes).length ∧
      (BitCodec.encode bytes).getD (9 * k) false = decide (k < bytes.length) := by
  have hlen : 9 * k < (BitCodec.encode bytes).length := by
    rw [bytes_encode_length]; omega
  refine ⟨hlen, ?_⟩
  have hd := bytes_encode_drop bytes k hk
  have hget : (BitCodec.encode bytes).getD (9 * k) false =
      ((BitCodec.encode bytes).drop (9 * k)).getD 0 false := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
  rw [hget, hd]
  by_cases hlt : k < bytes.length
  · rw [decide_eq_true hlt]
    have hcons : bytes.drop k = bytes[k] :: bytes.drop (k + 1) := List.drop_eq_getElem_cons hlt
    rw [hcons]
    rfl
  · have heq : bytes.drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [decide_eq_false hlt, heq]
    rfl

theorem bytes_encode_byte_slice (bytes : List UInt8) {k : Nat} (hk : k < bytes.length) :
    9 * k + 1 + 8 ≤ (BitCodec.encode bytes).length ∧
      ((BitCodec.encode bytes).drop (9 * k + 1)).take 8 = BitCodec.encode (bytes.getD k 0) := by
  have hlen : 9 * k + 1 + 8 ≤ (BitCodec.encode bytes).length := by
    rw [bytes_encode_length]; omega
  refine ⟨hlen, ?_⟩
  have hd := bytes_encode_drop bytes k (Nat.le_of_lt hk)
  have hcons : bytes.drop k = bytes[k] :: bytes.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hd1 : (BitCodec.encode bytes).drop (9 * k + 1) =
      BitCodec.encode bytes[k] ++ BitCodec.encode (bytes.drop (k + 1)) := by
    rw [show 9 * k + 1 = 9 * k + 1 from rfl, ← List.drop_drop, hd, hcons]
    rfl
  rw [hd1, List.take_left' (uint8_encode_length bytes[k]), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk]
  rfl

/-- Copy one bit from `(rN, rSB)` to the output stream `(rC, lenR)` (`19` instructions). -/
@[expose] def cpOutBit (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  rdBit rN rSB ++ putBit rC lenR false (o + 8)

theorem cpOutBit_length (lenR : Fin numRegs) (o : Nat) : (cpOutBit lenR o).length = 19 := by
  simp [cpOutBit, putBit_length]

theorem sp_cpOutBit {N o : Nat} (lenR : Fin numRegs) (ho : o + 19 ≤ N) :
    SmallP N (cpOutBit lenR o) := by
  unfold cpOutBit
  rw [smallP_append]
  exact ⟨sp_rdBit N rN rSB, sp_putBit rC lenR false (by simpa using by omega)⟩

/-- Copy `m` consecutive bits from `(rN, rSB)` to `(rC, lenR)` (`19 * m` instructions). -/
@[expose] def cpOutK (lenR : Fin numRegs) : Nat → Nat → List (RAMInstr numRegs)
  | 0, _ => []
  | m + 1, o => cpOutBit lenR o ++ cpOutK lenR m (o + 19)

theorem cpOutK_length (lenR : Fin numRegs) :
    ∀ (m o : Nat), (cpOutK lenR m o).length = 19 * m
  | 0, _ => rfl
  | m + 1, o => by simp [cpOutK, cpOutBit_length, cpOutK_length lenR m]; omega

theorem qfree_cpOutK (lenR : Fin numRegs) : ∀ (m o : Nat), QFree (cpOutK lenR m o)
  | 0, _ => QFree.nil
  | m + 1, o => (qfree_lit rfl).append (qfree_cpOutK lenR m (o + 19))

theorem sp_cpOutK {N : Nat} (lenR : Fin numRegs) :
    ∀ (m o : Nat), o + 19 * m ≤ N → SmallP N (cpOutK lenR m o)
  | 0, _, _ => trivial
  | m + 1, o, ho => by
      simp only [cpOutK, smallP_append]
      exact ⟨sp_cpOutBit lenR (by omega), sp_cpOutK lenR m (o + 19) (by omega)⟩

/-- Emit `m` zero bits to `(rC, lenR)` while keeping `rN` and `rI` untouched (`12 * m` instrs). -/
@[expose] def wrZeroK (lenR : Fin numRegs) : Nat → Nat → List (RAMInstr numRegs)
  | 0, _ => []
  | m + 1, o => wrConst lenR false o ++ wrZeroK lenR m (o + 12)

theorem wrZeroK_length (lenR : Fin numRegs) :
    ∀ (m o : Nat), (wrZeroK lenR m o).length = 12 * m
  | 0, _ => rfl
  | m + 1, o => by simp [wrZeroK, wrConst_length, wrZeroK_length lenR m]; omega

theorem qfree_wrZeroK (lenR : Fin numRegs) : ∀ (m o : Nat), QFree (wrZeroK lenR m o)
  | 0, _ => QFree.nil
  | m + 1, o => (qfree_wrConst lenR false o).append (qfree_wrZeroK lenR m (o + 12))

theorem sp_wrZeroK {N : Nat} (lenR : Fin numRegs) :
    ∀ (m o : Nat), o + 12 * m ≤ N → SmallP N (wrZeroK lenR m o)
  | 0, _, _ => trivial
  | m + 1, o, ho => by
      simp only [wrZeroK, smallP_append]
      exact ⟨sp_wrConst lenR false (by omega), sp_wrZeroK lenR m (o + 12) (by omega)⟩

/-- Read one bit from `BlobAt w m0 hb H p bs` at `(rN = p + 1, rSB = pos)` (`pos < bs.length`)
without disturbing `WrInv`, `rN`, or `rI`. -/
private theorem blob_rd_at {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {m0 : Nat → Nat} {r0 : Fin numRegs → Nat} {acc new bs : List Bool}
    {hb H p pos rem : Nat} {c : RAMCfg numRegs}
    (hBl : BlobAt w m0 hb H p bs) (hHC : H ≤ r0 rC) (hbsF : Fits w bs.length)
    (hpos : pos < bs.length) (hN : c.data.regs rN = p + 1) (hSB : c.data.regs rSB = pos)
    (hW : WrInv w lenR m0 r0 acc new rem c) :
    SafeAll w (rdBit rN rSB) c ∧
    WrInv w lenR m0 r0 acc new rem (execs (rdBit rN rSB) c) ∧
    (execs (rdBit rN rSB) c).data.regs rT = (if bs.getD pos false then 1 else 0) ∧
    (execs (rdBit rN rSB) c).data.regs rSB = pos + 1 ∧
    (execs (rdBit rN rSB) c).data.regs rN = p + 1 ∧
    (execs (rdBit rN rSB) c).data.regs rI = c.data.regs rI := by
  obtain ⟨hM, hT, hSB', hR⟩ := rdBitN_data c hW.pre.one hW.pre.wr
  have hw := hW.pre.wpos; have hlt := wordsFor_lt hw hpos; have hBl3 := hBl.2.2.1
  have hC0 := hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w) = bs.getD pos false := by
    have e1 := ((Computational.Proofs.WordRAM.Native.Bits.bitsAt_zero_iff hw m0 (p + 1) bs).mpr hBl.2.2.2) pos hpos
    simp only [Nat.zero_add] at e1
    have hmem : c.data.mem (p + 1 + pos / w) = m0 (p + 1 + pos / w) := by
      rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
    rw [hN, hSB, hmem, e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]; rfl
  exact ⟨rdBitN_safe_of c hw hW.pre.one hW.pre.wr
      (by rw [hN, hSB]; exact fits_mono hW.pre.fit (by rw [hC0]; omega))
      (by rw [hSB]; exact fits_mono hbsF (by omega)),
    hW.congr h13 hM (fun i a b _ _ _ d => hR i a b d), by rw [hT, e2], by rw [hSB', hSB],
    by rw [hR rN (by decide) (by decide) (by decide), hN], hR rI (by decide) (by decide) (by decide)⟩

private theorem cpOutBit_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (acc new bs : List Bool)
    (hb H ptr pos rem j o : Nat)
    (hBl : BlobAt w m0 hb H ptr bs) (hHC : H ≤ r0 rC) (hF : Fits w bs.length)
    (hpos : pos < bs.length) (hc : BlockAt p o (cpOutBit lenR o)) :
    ∃ g, DetB (spec := spec) w M p o 19
      (fun c => WrInv w lenR m0 r0 acc new (rem + 1) c ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = pos ∧ c.data.regs rI = j)
      g (fun _ c' => WrInv w lenR m0 r0 acc (new ++ [bs.getD pos false]) rem c' ∧ c'.data.regs rN = ptr + 1 ∧ c'.data.regs rSB = pos + 1 ∧ c'.data.regs rI = j) 19 := by
  obtain ⟨hc1, hc2⟩ := blockAt_app hc (rfl : (rdBit rN rSB).length = 8)
  have h1 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rN rSB) o hc1) (rfl : _ = 8)).mono'
    (Pre' := fun c => WrInv w lenR m0 r0 acc new (rem + 1) c ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = pos ∧ c.data.regs rI = j)
    (Q' := fun _ _ => True) (fun c ⟨hW, hN, hSB, _⟩ => (blob_rd_at h13 hBl hHC hF hpos hN hSB hW).1) (fun _ _ _ q => q) le_rfl
  obtain ⟨g2, h2⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 8) hc2
  have h12 := det_seq h1 (DetB.len_eq h2 (by simp [putBit_length] : (putBit rC lenR false (o + 8)).length = 11))
    (fun c _ ⟨hW, hN, hSB, _⟩ _ => let r := blob_rd_at h13 hBl hHC hF hpos hN hSB hW; ⟨m0, r0, acc, new, rem, bs.getD pos false, r.2.1, r.2.2.1⟩)
  refine ⟨_, DetB.len_eq (h12.mono' (t' := 19) (fun _ h => h) (fun c _ ⟨hW, hN, hSB, hI⟩ hq => ?_) (by decide)) (by decide)⟩
  have r := blob_rd_at h13 hBl hHC hF hpos hN hSB hW
  have a := hq.2 m0 r0 acc new rem (bs.getD pos false) r.2.1 r.2.2.1
  exact ⟨a.1, by rw [a.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, r.2.2.2.2.1],
    by rw [a.2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, r.2.2.2.1],
    by rw [a.2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, r.2.2.2.2.2, hI]⟩

private theorem cpOutK_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (acc bs : List Bool) (hb H ptr j : Nat)
    (hBl : BlobAt w m0 hb H ptr bs) (hHC : H ≤ r0 rC) (hF : Fits w bs.length) :
    ∀ (m pos rem o : Nat) (new : List Bool), pos + m ≤ bs.length → BlockAt p o (cpOutK lenR m o) →
      ∃ g, DetB (spec := spec) w M p o (19 * m)
        (fun c => WrInv w lenR m0 r0 acc new (m + rem) c ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = pos ∧ c.data.regs rI = j)
        g (fun _ c' => WrInv w lenR m0 r0 acc (new ++ (bs.drop pos).take m) rem c' ∧ c'.data.regs rN = ptr + 1 ∧ c'.data.regs rSB = pos + m ∧ c'.data.regs rI = j) (19 * m)
  | 0, pos, rem, o, new, _, _ =>
      ⟨id, DetB.len_eq ((det_straight (spec := spec) (w := w) (M := M) (p := p) [] o (fun _ hi => by simp at hi)).mono'
        (fun _ _ => trivial) (fun _ _ ⟨hW, hN, hSB, hI⟩ _ => ⟨by simpa using hW, hN, hSB, hI⟩) le_rfl) rfl⟩
  | m + 1, pos, rem, o, new, hpm, hc => by
      obtain ⟨hc1, hc2⟩ := blockAt_app hc (cpOutBit_length lenR o)
      obtain ⟨g1, h1⟩ := cpOutBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc new bs hb H ptr pos (m + rem) j o hBl hHC hF (by omega) hc1
      obtain ⟨g2, h2⟩ := cpOutK_det (spec := spec) lenR h13 m0 r0 acc bs hb H ptr j hBl hHC hF m (pos + 1) rem (o + 19) (new ++ [bs.getD pos false]) (by omega) hc2
      have h12 := det_seq (h1.mono'
        (Pre' := fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = pos ∧ c.data.regs rI = j)
        (Q' := fun _ c' => WrInv w lenR m0 r0 acc (new ++ [bs.getD pos false]) (m + rem) c' ∧ c'.data.regs rN = ptr + 1 ∧ c'.data.regs rSB = pos + 1 ∧ c'.data.regs rI = j)
        (fun _ ⟨hW, hN, hSB, hI⟩ => ⟨hW.mono (by omega), hN, hSB, hI⟩) (fun _ _ _ q => q) le_rfl) h2 (fun _ _ _ q => q)
      refine ⟨_, DetB.len_eq (h12.mono' (t' := 19 * (m + 1)) (fun _ h => h) (fun _ _ _ ⟨_, hW2, hN2, hSB2, hI2⟩ => ?_) (by omega)) (by omega)⟩
      have hdrop : (bs.drop pos).take (m + 1) = bs.getD pos false :: (bs.drop (pos + 1)).take m := by
        rw [List.drop_eq_getElem_cons (by omega : pos < bs.length), List.take_succ_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      exact ⟨hW2.new_eq (by rw [hdrop, List.append_assoc, List.singleton_append]), hN2, by omega, hI2⟩

private theorem wrZeroOne_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (acc new : List Bool) (rem j o : Nat)
    (hc : BlockAt p o (wrConst lenR false o)) :
    ∃ g, DetB (spec := spec) w M p o 12
      (fun c => WrInv w lenR m0 r0 acc new (rem + 1) c ∧ c.data.regs rN = 0 ∧ c.data.regs rI = j)
      g (fun _ c' => WrInv w lenR m0 r0 acc (new ++ [false]) rem c' ∧ c'.data.regs rN = 0 ∧ c'.data.regs rI = j) 12 := by
  obtain ⟨g, hg⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 false o hc
  refine ⟨g, (DetB.len_eq hg (wrConst_length lenR false o)).mono' (fun _ ⟨hW, _, _⟩ => ⟨m0, r0, acc, new, rem, hW⟩)
    (fun c _ ⟨hW, hN, hI⟩ hq => ?_) le_rfl⟩
  have a := hq m0 r0 acc new rem hW
  exact ⟨a.1, (a.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hN,
    (a.2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans hI⟩

private theorem wrZeroK_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (acc : List Bool) (j : Nat) :
    ∀ (m rem o : Nat) (new : List Bool), BlockAt p o (wrZeroK lenR m o) →
      ∃ g, DetB (spec := spec) w M p o (12 * m)
        (fun c => WrInv w lenR m0 r0 acc new (m + rem) c ∧ c.data.regs rN = 0 ∧ c.data.regs rI = j)
        g (fun _ c' => WrInv w lenR m0 r0 acc (new ++ List.replicate m false) rem c' ∧ c'.data.regs rN = 0 ∧ c'.data.regs rI = j) (12 * m)
  | 0, rem, o, new, _ =>
      ⟨id, DetB.len_eq ((det_straight (spec := spec) (w := w) (M := M) (p := p) [] o (fun _ hi => by simp at hi)).mono'
        (fun _ _ => trivial) (fun _ _ ⟨hW, hN, hI⟩ _ => ⟨by simpa using hW, hN, hI⟩) le_rfl) rfl⟩
  | m + 1, rem, o, new, hc => by
      obtain ⟨hc1, hc2⟩ := blockAt_app hc (wrConst_length lenR false o)
      obtain ⟨g1, h1⟩ := wrZeroOne_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc new (m + rem) j o hc1
      obtain ⟨g2, h2⟩ := wrZeroK_det (spec := spec) lenR h13 m0 r0 acc j m rem (o + 12) (new ++ [false]) hc2
      have h12 := det_seq (h1.mono'
        (Pre' := fun c => WrInv w lenR m0 r0 acc new (m + 1 + rem) c ∧ c.data.regs rN = 0 ∧ c.data.regs rI = j)
        (Q' := fun _ c' => WrInv w lenR m0 r0 acc (new ++ [false]) (m + rem) c' ∧ c'.data.regs rN = 0 ∧ c'.data.regs rI = j)
        (fun _ ⟨hW, hN, hI⟩ => ⟨hW.mono (by omega), hN, hI⟩) (fun _ _ _ q => q) le_rfl) h2 (fun _ _ _ q => q)
      exact ⟨_, DetB.len_eq (h12.mono' (t' := 12 * (m + 1)) (fun _ h => h)
        (fun _ _ _ ⟨_, hW2, hN2, hI2⟩ => ⟨hW2.new_eq (by rw [List.replicate_succ, List.append_assoc, List.singleton_append]), hN2, hI2⟩) (by omega)) (by omega)⟩

/-- Flag-check suffix (`11` instructions): read the next cons-flag bit at `(rN, rSB)` and clear
`rN := 0` if that flag is `false`. -/
@[expose] def saltCheckNext (o : Nat) : List (RAMInstr numRegs) :=
  rdBit rN rSB ++ iteC (.eq rT rZ) (o + 8) (fun _ => []) (fun _ => [.const rN 0])

theorem saltCheckNext_length (o : Nat) : (saltCheckNext o).length = 11 := by
  simp [saltCheckNext, iteC]

theorem qfree_saltCheckNext (o : Nat) : QFree (saltCheckNext o) :=
  (qfree_lit rfl).append (qfree_iteC _ _ _ _ (fun _ => QFree.nil) (fun _ => qfree_lit rfl))

theorem sp_saltCheckNext {N o : Nat} (ho : o + 11 ≤ N) : SmallP N (saltCheckNext o) := by
  unfold saltCheckNext
  rw [smallP_append]
  refine ⟨sp_rdBit N rN rSB, ?_⟩
  exact sp_iteC (lE := 0) (lT := 1) rfl rfl (by omega) trivial (by simp [SmallP, SmallF])

/-- Setup before the 32-byte loop (`20` instructions, constants `≤ 8` only): sets `rN = 0` on
`none` or `some []`, sets `(rN = p + 1, rSB = 1)` on `some (b :: _)`, and sets `rI = 32`. -/
@[expose] def effSaltInit (o : Nat) : List (RAMInstr numRegs) :=
  .copy rX rR ::
    (iteC (.eq rX rZ) (o + 1)
      (fun o' => [.load rN rX, .bin .add rN rN rONE, .const rSB 0] ++ saltCheckNext (o' + 3))
      (fun _ => [.const rN 0]) ++
    [.const rI 8, .bin .add rI rI rI, .bin .add rI rI rI])

theorem effSaltInit_length (o : Nat) : (effSaltInit o).length = 21 := by
  simp [effSaltInit, iteC, saltCheckNext_length]

theorem qfree_effSaltInit (o : Nat) : QFree (effSaltInit o) :=
  QFree.cons rfl ((qfree_iteC _ _ _ _
    (fun o' => (qfree_lit rfl).append (qfree_saltCheckNext (o' + 3)))
    (fun _ => qfree_lit rfl)).append (qfree_lit rfl))

theorem sp_effSaltInit {N o : Nat} (h8 : 8 ≤ N) (ho : o + 21 ≤ N) :
    SmallP N (effSaltInit o) := by
  unfold effSaltInit
  refine ⟨trivial, ?_⟩
  rw [smallP_append]
  refine ⟨?_, by simp [SmallP, SmallF]; omega⟩
  refine sp_iteC (lE := 14) (lT := 1)
    (by simp [saltCheckNext_length]) rfl (by omega) ?_ (by simp [SmallP, SmallF])
  rw [smallP_append]
  exact ⟨by simp [SmallP, SmallF], sp_saltCheckNext (by omega)⟩

/-- Body of the 32-byte effective-salt loop (`262` instructions): if `rN = 0`, emit 8 zero bits;
otherwise copy 8 byte bits, read the next cons-flag, clear `rN` on `false`, and decrement `rI`. -/
@[expose] def effSaltBody (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  iteC (.eq rN rZ) o
    (fun o' => cpOutK lenR 8 o' ++ saltCheckNext (o' + 152))
    (fun o' => wrZeroK lenR 8 o') ++
  [.bin .sub rI rI rONE]

theorem effSaltBody_length (lenR : Fin numRegs) (o : Nat) :
    (effSaltBody lenR o).length = 262 := by
  simp [effSaltBody, iteC, cpOutK_length, saltCheckNext_length, wrZeroK_length]

theorem qfree_effSaltBody (lenR : Fin numRegs) (o : Nat) : QFree (effSaltBody lenR o) :=
  (qfree_iteC _ _ _ _
    (fun o' => (qfree_cpOutK lenR 8 o').append (qfree_saltCheckNext (o' + 152)))
    (fun o' => qfree_wrZeroK lenR 8 o')).append (qfree_lit rfl)

theorem sp_effSaltBody {N o : Nat} (lenR : Fin numRegs) (ho : o + 262 ≤ N) :
    SmallP N (effSaltBody lenR o) := by
  unfold effSaltBody
  rw [smallP_append]
  refine ⟨?_, by simp [SmallP, SmallF]⟩
  refine sp_iteC (lE := 163) (lT := 96)
    (by simp [cpOutK_length, saltCheckNext_length]) (by simp [wrZeroK_length]) (by omega) ?_
    (sp_wrZeroK lenR 8 _ (by omega))
  rw [smallP_append]
  exact ⟨sp_cpOutK lenR 8 _ (by omega), sp_saltCheckNext (by omega)⟩

/-- Full 32-byte effective-salt serializer code (`21 + 264 = 285` instructions). -/
@[expose] def effSaltCode (lenR : Fin numRegs) (o : Nat) : List (RAMInstr numRegs) :=
  effSaltInit o ++ loopC (.eq rI rZ) (o + 21) (effSaltBody lenR)

theorem effSaltCode_length (lenR : Fin numRegs) (o : Nat) :
    (effSaltCode lenR o).length = 285 := by
  simp [effSaltCode, effSaltInit_length, loopC_length, effSaltBody_length]

theorem qfree_effSaltCode (lenR : Fin numRegs) (o : Nat) : QFree (effSaltCode lenR o) :=
  (qfree_effSaltInit o).append (QFree.cons rfl
    ((qfree_effSaltBody lenR (o + 22)).append (qfree_lit rfl)))

theorem sp_effSaltCode {N o : Nat} (lenR : Fin numRegs) (h8 : 8 ≤ N) (ho : o + 285 ≤ N) :
    SmallP N (effSaltCode lenR o) := by
  unfold effSaltCode
  rw [smallP_append]
  exact ⟨sp_effSaltInit h8 (by omega),
    sp_loopC (lB := 262) (effSaltBody_length lenR _) (by omega) (sp_effSaltBody lenR (by omega))⟩

/-- Mode state after `k` emitted bytes (`0 ≤ k ≤ 32`) on `salt? : Option Bytes`. -/
@[expose] def SaltMode (w hb H R : Nat) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat)
    (salt? : Option Bytes) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  match salt? with
  | none => c.data.regs rN = 0
  | some bytes =>
      0 < m0 R ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧ H ≤ r0 rC ∧
      Fits w (BitCodec.encode bytes).length ∧
      if k < bytes.length then
        c.data.regs rN = m0 R + 1 ∧ c.data.regs rSB = 9 * k + 1
      else
        c.data.regs rN = 0

theorem SaltMode.congr {w hb H R : Nat} {m0 : Nat → Nat} {r0 : Fin numRegs → Nat}
    {salt? : Option Bytes} {k : Nat} {c c' : RAMCfg numRegs}
    (h : SaltMode w hb H R m0 r0 salt? k c)
    (hN : c'.data.regs rN = c.data.regs rN) (hSB : c'.data.regs rSB = c.data.regs rSB) :
    SaltMode w hb H R m0 r0 salt? k c' := by
  cases salt? with
  | none => exact hN.trans h
  | some bytes =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      refine ⟨h1, h2, h3, h4, ?_⟩
      split_ifs with hk
      · simp only [hk, ↓reduceIte] at h5
        exact ⟨hN.trans h5.1, hSB.trans h5.2⟩
      · simp only [hk, ↓reduceIte] at h5
        exact hN.trans h5

/-- Loop invariant of `effSaltCode`: `j ≤ 32` bytes remain (`32 - j` emitted). -/
@[expose] def SaltInv (w hb H R : Nat) (lenR : Fin numRegs)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (acc : List Bool) (salt? : Option Bytes)
    (j : Nat) (c : RAMCfg numRegs) : Prop :=
  j ≤ 32 ∧ c.data.regs rI = j ∧
    WrInv w lenR m0 r0 acc (effPrefixBits salt? (32 - j)) (8 * j) c ∧
    SaltMode w hb H R m0 r0 salt? (32 - j) c

/-- Execute `saltCheckNext` at byte boundary `k ≤ bytes.length` (`rSB = 9 * k`, `rN = ptr + 1`),
transitioning to `SaltMode` at `k`. -/
private theorem saltCheckNext_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (acc new : List Bool) (bytes : Bytes)
    (hb H R k rem j o : Nat)
    (hptr : 0 < m0 R) (hBl : BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes))
    (hHC : H ≤ r0 rC) (hF : Fits w (BitCodec.encode bytes).length)
    (hk : k ≤ bytes.length) (hc : BlockAt p o (saltCheckNext o)) :
    ∃ g, DetB (spec := spec) w M p o 11
      (fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rN = m0 R + 1 ∧ c.data.regs rSB = 9 * k ∧ c.data.regs rI = j)
      g (fun _ c' => WrInv w lenR m0 r0 acc new rem c' ∧ SaltMode w hb H R m0 r0 (some bytes) k c' ∧ c'.data.regs rI = j) 11 := by
  obtain ⟨hc1, hc2⟩ := blockAt_app hc (rfl : (rdBit rN rSB).length = 8)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hc2
  obtain ⟨hflag_lt, hflag_val⟩ := bytes_encode_flag bytes hk
  have h1 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rN rSB) o hc1) (rfl : _ = 8)).mono'
    (Pre' := fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rN = m0 R + 1 ∧ c.data.regs rSB = 9 * k ∧ c.data.regs rI = j)
    (Q' := fun _ _ => True) (fun c ⟨hW, hN, hSB, _⟩ => (blob_rd_at h13 hBl hHC hF hflag_lt hN hSB hW).1) (fun _ _ _ q => q) le_rfl
  by_cases hlt : k < bytes.length
  · have hE0 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) [] (o + 8 + 1) hE) (rfl : ([] : List (RAMInstr numRegs)).length = 0)).mono'
      (Pre' := fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rN = m0 R + 1 ∧ c.data.regs rSB = 9 * k + 1 ∧ c.data.regs rI = j)
      (Q' := fun _ c' => WrInv w lenR m0 r0 acc new rem c' ∧ c'.data.regs rN = m0 R + 1 ∧ c'.data.regs rSB = 9 * k + 1 ∧ c'.data.regs rI = j)
      (fun _ _ => trivial) (fun _ _ h _ => h) le_rfl
    have hI := det_ite_false (.eq rT rZ) (Pre := fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rT = 1 ∧ c.data.regs rN = m0 R + 1 ∧ c.data.regs rSB = 9 * k + 1 ∧ c.data.regs rI = j)
      hbr hj hE0 (fun c _ ⟨hW, hT1, _⟩ => by simp [condHolds, hT1, hW.pre.zero])
      (fun _ _ ⟨hW, _, hN, hSB, hI'⟩ => ⟨hW.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl), hN, hSB, hI'⟩)
    have h12 := det_seq h1 hI (fun c _ ⟨hW, hN, hSB, hI'⟩ _ => by
      have r := blob_rd_at h13 hBl hHC hF hflag_lt hN hSB hW
      exact ⟨r.2.1, by rw [r.2.2.1, hflag_val, decide_eq_true hlt]; rfl, r.2.2.2.2.1, r.2.2.2.1, r.2.2.2.2.2.trans hI'⟩)
    exact ⟨_, DetB.len_eq (h12.mono' (t' := 11) (fun _ h => h) (fun _ _ _ ⟨_, hW', hN', hSB', hI'⟩ =>
      ⟨hW'.congr h13 rfl (fun _ _ _ _ _ _ _ => by simp [goto]), ⟨hptr, hBl, hHC, hF, by simp only [hlt, ↓reduceIte]; exact ⟨by simpa [goto] using hN', by simpa [goto] using hSB'⟩⟩, by simpa [goto] using hI'⟩) (by decide)) (by decide)⟩
  · have hT0 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const rN 0] _ hT) (rfl : _ = 1)).mono'
      (Pre' := fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rI = j)
      (Q' := fun _ c' => WrInv w lenR m0 r0 acc new rem c' ∧ c'.data.regs rN = 0 ∧ c'.data.regs rI = j)
      (fun _ _ => ⟨Nat.two_pow_pos w, trivial⟩)
      (fun _ _ ⟨hW, hI'⟩ _ => ⟨hW.set h13 rN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) 0 rfl, by simp [exec], by simpa [exec] using hI'⟩) le_rfl
    have hI := det_ite_true (.eq rT rZ) (Pre := fun c => WrInv w lenR m0 r0 acc new rem c ∧ c.data.regs rT = 0 ∧ c.data.regs rI = j)
      hbr hj hT0 (fun c _ ⟨hW, hT0', _⟩ => by simp [condHolds, hT0', hW.pre.zero])
      (fun _ _ ⟨hW, _, hI'⟩ => ⟨hW.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl), hI'⟩)
    have h12 := det_seq h1 hI (fun c _ ⟨hW, hN, hSB, hI'⟩ _ => by
      have r := blob_rd_at h13 hBl hHC hF hflag_lt hN hSB hW
      exact ⟨r.2.1, by rw [r.2.2.1, hflag_val, decide_eq_false hlt]; rfl, r.2.2.2.2.2.trans hI'⟩)
    exact ⟨_, DetB.len_eq (h12.mono' (t' := 11) (fun _ h => h) (fun _ _ _ ⟨_, hW', hN', hI'⟩ =>
      ⟨hW', ⟨hptr, hBl, hHC, hF, by simp only [hlt, ↓reduceIte]; exact hN'⟩, hI'⟩) (by decide)) (by decide)⟩

private theorem det_vac_of {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w o len t : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : ∀ c, Pre c → False) : ∃ g, DetB (spec := spec) w M p o len Pre g Q t :=
  ⟨id, (Computational.Proofs.WordRAM.Compile.MacroExtDet.det_vac (spec := spec)
    (w := w) (M := M) (p := p) o len t id (fun _ _ => False)).mono'
    (fun c hc => h c hc) (fun c _ hc _ => False.elim (h c hc)) le_rfl⟩

private theorem effSaltBody_zero_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (acc : List Bool) (salt? : Option Bytes)
    (hb H R q j : Nat) (hj32 : j < 32)
    (hbr : p[q]? = some (.branch (.eq rN rZ) (q + (cpOutK lenR 8 (q + 1) ++ saltCheckNext (q + 1 + 152)).length + 2)))
    (hj : p[q + (cpOutK lenR 8 (q + 1) ++ saltCheckNext (q + 1 + 152)).length + 1]? =
      some (.jump (q + ((cpOutK lenR 8 (q + 1) ++ saltCheckNext (q + 1 + 152)).length + 2 +
        (wrZeroK lenR 8 (q + (cpOutK lenR 8 (q + 1) ++ saltCheckNext (q + 1 + 152)).length + 2)).length))))
    (hT : BlockAt p (q + (cpOutK lenR 8 (q + 1) ++ saltCheckNext (q + 1 + 152)).length + 2)
      (wrZeroK lenR 8 (q + (cpOutK lenR 8 (q + 1) ++ saltCheckNext (q + 1 + 152)).length + 2)))
    (hZero : effByte salt? (32 - (j + 1)) = 0)
    (hMode0 : ∀ c, SaltMode w hb H R m0 r0 salt? (32 - (j + 1)) c → c.data.regs rN = 0)
    (hModeNext : ∀ c c', SaltMode w hb H R m0 r0 salt? (32 - (j + 1)) c → c'.data.regs rN = 0 →
      SaltMode w hb H R m0 r0 salt? (32 - j) c') :
    ∃ g, DetB (spec := spec) w M p q 261
      (fun c => SaltInv w hb H R lenR m0 r0 acc salt? (j + 1) c ∧ c.data.regs rI - 1 = j) g
      (fun c c' => c.data.regs rI - 1 = j →
        c.data.regs rI - 1 < 32 ∧ c'.data.regs rI = (c.data.regs rI - 1) + 1 ∧
        WrInv w lenR m0 r0 acc (effPrefixBits salt? (32 - (c.data.regs rI - 1))) (8 * (c.data.regs rI - 1)) c' ∧
        SaltMode w hb H R m0 r0 salt? (32 - (c.data.regs rI - 1)) c') 199 := by
  obtain ⟨gZ, hZ⟩ := wrZeroK_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
    m0 r0 acc (j + 1) 8 (8 * j) _ (effPrefixBits salt? (32 - (j + 1))) hT
  have hI := det_ite_true (.eq rN rZ)
    (Pre := fun c => SaltInv w hb H R lenR m0 r0 acc salt? (j + 1) c ∧ c.data.regs rI - 1 = j)
    hbr hj hZ
    (fun c _ ⟨⟨_, _, hW, hM⟩, _⟩ => by simp [condHolds, hMode0 c hM, hW.pre.zero])
    (fun c _ ⟨⟨_, hI', hW, hM⟩, _⟩ =>
      ⟨(hW.mono (by omega)).congr h13 rfl (fun _ _ _ _ _ _ _ => rfl), hMode0 c hM, hI'⟩)
  refine ⟨_, DetB.len_eq (hI.mono' (t' := 199) (fun _ h => h)
    (fun _ _ ⟨⟨_, _, _, hM⟩, _⟩ ⟨hW', hN', hI'⟩ hpar => ?_) (by decide))
    (by simp [cpOutK_length, saltCheckNext_length, wrZeroK_length])⟩
  rw [hpar]
  refine ⟨hj32, hI', ?_, hModeNext _ _ hM hN'⟩
  rw [show 32 - j = 32 - (j + 1) + 1 by omega]
  exact hW'.new_eq (by dsimp only [effPrefixBits]; rw [hZero, uint8_zero_encode])

private theorem effSaltBody_det {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (hw6 : 6 ≤ w)
    (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (acc : List Bool) (salt? : Option Bytes)
    (hb H R q : Nat) (hc : BlockAt p q (effSaltBody lenR q)) :
    ∃ gB, ∀ j, DetB (spec := spec) w M p q (effSaltBody lenR q).length
      (SaltInv w hb H R lenR m0 r0 acc salt? (j + 1)) gB
      (fun _ c' => SaltInv w hb H R lenR m0 r0 acc salt? j c') 200 := by
  obtain ⟨hite, hdec⟩ := blockAt_app hc (by simp [iteC, cpOutK_length, saltCheckNext_length,
    wrZeroK_length] : (iteC (.eq rN rZ) q _ _).length = 261)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hSub := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .sub rI rI rONE] (q + 261) hdec) (rfl : _ = 1)).mono'
    (Pre' := fun c => ∃ j < 32, c.data.regs rI = j + 1 ∧ c.data.regs rONE = 1)
    (Q' := fun c c' => ∀ j, j < 32 → c.data.regs rI = j + 1 →
      WrInv w lenR m0 r0 acc (effPrefixBits salt? (32 - j)) (8 * j) c →
      SaltMode w hb H R m0 r0 salt? (32 - j) c → SaltInv w hb H R lenR m0 r0 acc salt? j c')
    (fun c ⟨j, hj32, hI, h1⟩ => by
      have hjF : Fits w j := lt_of_lt_of_le (by omega : j < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hw6)
      simp [SafeAll, Safe, RAMBinOp.eval, hI, h1, hjF])
    (fun c _ _ _ j hj32 hI hW hM => ⟨by omega, by simp [exec, RAMBinOp.eval, hI, hW.pre.one],
      hW.set h13 rI (Or.inr (Or.inr (Or.inl rfl))) _ rfl, hM.congr (by simp [exec]) (by simp [exec])⟩) le_rfl
  obtain ⟨gI, hGI⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
    (o := q) (len := 261) (t := 199)
    (fun c => ∃ j, SaltInv w hb H R lenR m0 r0 acc salt? (j + 1) c) (fun c => c.data.regs rI - 1)
    (fun j c => SaltInv w hb H R lenR m0 r0 acc salt? (j + 1) c ∧ c.data.regs rI - 1 = j)
    (fun c c' => let j := c.data.regs rI - 1
      j < 32 ∧ c'.data.regs rI = j + 1 ∧
      WrInv w lenR m0 r0 acc (effPrefixBits salt? (32 - j)) (8 * j) c' ∧
      SaltMode w hb H R m0 r0 salt? (32 - j) c')
    (fun c ⟨j, hj⟩ => by have := hj.2.1; exact ⟨by simpa [this] using hj, by omega⟩)
    (fun j => by
      by_cases hj32 : j < 32
      · set k := 32 - (j + 1); have hk1 : 32 - j = k + 1 := by omega
        cases salt? with
        | none =>
            exact effSaltBody_zero_det lenR h13 m0 r0 acc none hb H R q j hj32 hbr hj hT rfl
              (fun _ hM => hM) (fun _ _ _ hN' => hN')
        | some bytes =>
            by_cases hkb : k < bytes.length
            · obtain ⟨hE1, hE2⟩ := blockAt_app hE (cpOutK_length lenR 8 (q + 1))
              by_cases hBvalid : 0 < m0 R ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧
                  H ≤ r0 rC ∧ Fits w (BitCodec.encode bytes).length
              · obtain ⟨hptr, hBl, hHC, hF⟩ := hBvalid
                obtain ⟨hlenB, hsliceB⟩ := bytes_encode_byte_slice bytes hkb
                obtain ⟨gC, hC⟩ := cpOutK_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
                  m0 r0 acc (BitCodec.encode bytes) hb H (m0 R) (j + 1) hBl hHC hF
                  8 (9 * k + 1) (8 * j) (q + 1) (effPrefixBits (some bytes) k) hlenB hE1
                obtain ⟨gN, hN⟩ := saltCheckNext_det (spec := spec) (w := w) (M := M) (p := p)
                  lenR h13 m0 r0 acc (effPrefixBits (some bytes) (k + 1)) bytes
                  hb H R (k + 1) (8 * j) (j + 1) (q + 1 + 152) hptr hBl hHC hF (by omega) hE2
                have hCN' := DetB.len_eq (det_seq hC hN (fun _ _ _ ⟨hW1, hN1, hSB1, hI1⟩ =>
                  ⟨hW1.new_eq (by rw [hsliceB]; rfl), hN1, by omega, hI1⟩)) (by decide : 19 * 8 + 11 = 163)
                have hI := det_ite_false (.eq rN rZ)
                  (Pre := fun c => SaltInv w hb H R lenR m0 r0 acc (some bytes) (j + 1) c ∧
                    c.data.regs rI - 1 = j)
                  hbr hj hCN'
                  (fun c _ ⟨⟨_, _, hW, hM⟩, _⟩ => by
                    have h5 := hM.2.2.2.2; simp only [show 32 - (j + 1) < bytes.length from hkb, ↓reduceIte] at h5
                    simp only [condHolds, decide_eq_false_iff_not, h5.1, hW.pre.zero]; omega)
                  (fun c _ ⟨⟨_, hI', hW, hM⟩, _⟩ => by
                    have h5 := hM.2.2.2.2; simp only [show 32 - (j + 1) < bytes.length from hkb, ↓reduceIte] at h5
                    exact ⟨(hW.mono (by omega)).congr h13 rfl (fun _ _ _ _ _ _ _ => rfl), h5.1, h5.2, hI'⟩)
                refine ⟨_, DetB.len_eq (hI.mono' (t' := 199) (fun _ h => h)
                  (fun _ _ _ ⟨_, hW', hM', hI'⟩ hpar => ?_) (by decide))
                  (by simp [cpOutK_length, saltCheckNext_length, wrZeroK_length])⟩
                rw [hpar]
                refine ⟨hj32, by simpa [goto] using hI', ?_, ?_⟩
                · rw [hk1]; exact hW'.congr h13 rfl (fun _ _ _ _ _ _ _ => by simp [goto])
                · rw [hk1]; exact hM'.congr (by simp [goto]) (by simp [goto])
              · exact det_vac_of fun _ ⟨⟨_, _, _, h1, h2, h3, h4, _⟩, _⟩ => hBvalid ⟨h1, h2, h3, h4⟩
            · exact effSaltBody_zero_det lenR h13 m0 r0 acc (some bytes) hb H R q j hj32 hbr hj hT
                (by change effByte (some bytes) k = 0; simp [effByte, List.getElem?_eq_none (by omega : bytes.length ≤ k)])
                (fun _ hM => by have h5 := hM.2.2.2.2; simp only [show ¬(32 - (j + 1) < bytes.length) from hkb, ↓reduceIte] at h5; exact h5)
                (fun _ _ ⟨h1, h2, h3, h4, _⟩ hN' => ⟨h1, h2, h3, h4, by rw [hk1]; simp only [show ¬(k + 1 < bytes.length) by omega, ↓reduceIte]; exact hN'⟩)
      · exact det_vac_of fun _ ⟨⟨hj', _⟩, _⟩ => hj32 (by omega))
  refine ⟨fun c => execs [RAMInstr.bin .sub rI rI rONE] (gI c), fun j => ?_⟩
  have hIte : DetB (spec := spec) w M p q 261 (SaltInv w hb H R lenR m0 r0 acc salt? (j + 1)) gI
      (fun _ c' => j < 32 ∧ c'.data.regs rI = j + 1 ∧
        WrInv w lenR m0 r0 acc (effPrefixBits salt? (32 - j)) (8 * j) c' ∧
        SaltMode w hb H R m0 r0 salt? (32 - j) c') 199 :=
    hGI.mono' (fun _ h => ⟨j, h⟩) (fun c _ h hq => by
      have heq : c.data.regs rI - 1 = j := by have := h.2.1; omega
      simpa [heq] using hq) le_rfl
  exact DetB.len_eq ((det_seq hIte hSub (fun _ _ _ ⟨hj32, hI', hW', _⟩ => ⟨j, hj32, hI', hW'.pre.one⟩)).mono'
    (t' := 200) (fun _ h => h)
    (fun _ _ _ ⟨⟨hj32, hI', hW', hM'⟩, hS⟩ => hS j hj32 hI' hW' hM') (by decide))
    (effSaltBody_length lenR q).symm

/-- Native `NSerI` for `pqPrfMkIface`'s `.inr s` (`salt? : Option Bytes ↦ effectiveHkdfSaltBytes`). -/
@[expose] def effSalt32Ser {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (hw6 : 6 ≤ w)
    (s : ℕ+) : NSerI (S := pqAtomicSig) w sEnc lenR (.opt (.base (AtomicSort.pbytes s))) [] where
  code := effSaltCode lenR
  len := 285
  code_length := effSaltCode_length lenR
  qfree := qfree_effSaltCode lenR
  bits salt? := (effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode
  time _ := 6800
  bits_le_time salt? := by
    rw [← effPrefixBits_32_eq salt?, effPrefixBits_length]
    decide
  ok {ι spec _ _} M p o hb H R salt? acc hc := by
    have hlen256 : ((effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode).length = 256 := by
      rw [← effPrefixBits_32_eq salt?, effPrefixBits_length]
    rw [hlen256]
    obtain ⟨hInit, hLoop⟩ := blockAt_app hc (effSaltInit_length o)
    obtain ⟨hbrL, hjL, hBody⟩ := loopC_parts hLoop
    refine det_param (spec := spec) (w := w) (M := M) (p := p) (o := o) (len := 285) (t := 6800)
      (NSerPre (S := pqAtomicSig) w sEnc lenR hb H R (.opt (.base (AtomicSort.pbytes s))) salt? [] acc 256)
      (fun c => (c.data.mem, c.data.regs))
      (fun mr c => NSerPre (S := pqAtomicSig) w sEnc lenR hb H R (.opt (.base (AtomicSort.pbytes s))) salt? [] acc 256 c ∧ (c.data.mem, c.data.regs) = mr)
      (WrPost w lenR acc ((effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode)) (fun _ h => ⟨h, rfl⟩)
      (fun ⟨m0, r0⟩ => by
        obtain ⟨hCopy, hInitRest⟩ := blockAt_app (show BlockAt p o ([RAMInstr.copy rX rR] ++
          (iteC (.eq rX rZ) (o + 1) (fun o' => [RAMInstr.load rN rX, .bin .add rN rN rONE, .const rSB 0] ++ saltCheckNext (o' + 3))
            (fun _ => [RAMInstr.const rN 0]) ++ [RAMInstr.const rI 8, .bin .add rI rI rI, .bin .add rI rI rI])) from hInit) rfl
        obtain ⟨hInitIte, hSet32⟩ := blockAt_app (n := 17) hInitRest (by simp [iteC, saltCheckNext_length])
        obtain ⟨hbrI, hjI, hEI, hTI⟩ := iteC_parts hInitIte
        have hfit : ∀ n < 64, Fits w n := fun n hn => lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two hw6)
        have hCpy := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.copy rX rR] o hCopy) (rfl : _ = 1)).mono'
          (Pre' := fun c => NSerPre (S := pqAtomicSig) w sEnc lenR hb H R (.opt (.base (AtomicSort.pbytes s))) salt? [] acc 256 c ∧ (c.data.mem, c.data.regs) = (m0, r0))
          (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
        have hS32 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
          [RAMInstr.const rI 8, .bin .add rI rI rI, .bin .add rI rI rI] (o + 1 + 17) hSet32) (rfl : _ = 3)).mono'
          (Pre' := fun c => WrInv w lenR m0 r0 acc [] 256 c ∧ SaltMode w hb H R m0 r0 salt? 0 c)
          (Q' := fun _ c' => SaltInv w hb H R lenR m0 r0 acc salt? 32 c')
          (fun _ _ => by simp [SafeAll, Safe, exec, RAMBinOp.eval, hfit 8 (by decide), hfit 16 (by decide), hfit 32 (by decide)])
          (fun c _ ⟨hW, hM⟩ _ => by
            let c1 := exec (.const rI 8) c; let c2 := exec (.bin .add rI rI rI) c1
            exact ⟨le_rfl, by simp [execs, exec, RAMBinOp.eval],
              (((hW.set (c' := c1) h13 rI (Or.inr (Or.inr (Or.inl rfl))) 8 rfl).set
                (c' := c2) h13 rI (Or.inr (Or.inr (Or.inl rfl))) 16 (by simp [c2, c1, exec, RAMBinOp.eval])).set
                h13 rI (Or.inr (Or.inr (Or.inl rfl))) 32 (by simp [c2, c1, execs, exec, RAMBinOp.eval])),
              hM.congr (by simp [execs, exec]) (by simp [execs, exec])⟩) le_rfl
        have hInitMid : ∃ gM, DetB (spec := spec) w M p (o + 1) 17
            (fun c => WrInv w lenR m0 r0 acc [] 256 c ∧ c.data.regs rX = R ∧ H ≤ r0 rC ∧
              Computational.Proofs.WordRAM.Compile.Interface.Repr (S := pqAtomicSig) w sEnc hb H m0 (.opt (.base (AtomicSort.pbytes s))) salt? R)
            gM (fun _ c' => WrInv w lenR m0 r0 acc [] 256 c' ∧ SaltMode w hb H R m0 r0 salt? 0 c') 16 := by
          cases salt? with
          | none =>
              have hTN := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const rN 0] _ hTI) (rfl : _ = 1)).mono'
                (Pre' := fun c => WrInv w lenR m0 r0 acc [] 256 c) (Q' := fun _ c' => WrInv w lenR m0 r0 acc [] 256 c' ∧ c'.data.regs rN = 0)
                (fun _ _ => ⟨hfit 0 (by decide), trivial⟩)
                (fun _ _ hW _ => ⟨hW.set h13 rN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) 0 rfl, by simp [exec]⟩) le_rfl
              exact ⟨_, DetB.len_eq ((det_ite_true (.eq rX rZ)
                (Pre := fun c => WrInv w lenR m0 r0 acc [] 256 c ∧ c.data.regs rX = R ∧ H ≤ r0 rC ∧
                  Computational.Proofs.WordRAM.Compile.Interface.Repr (S := pqAtomicSig) w sEnc hb H m0 (.opt (.base (AtomicSort.pbytes s))) none R)
                hbrI hjI hTN (fun c _ ⟨hW, hX, _, hrep⟩ => by simp [condHolds, hX, show R = 0 from hrep, hW.pre.zero])
                (fun _ _ ⟨hW, _⟩ => hW.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl))).mono'
                (t' := 16) (fun _ h => h) (fun _ _ _ q => q) (by decide)) (by simp [saltCheckNext_length])⟩
          | some bytes =>
              by_cases hSom : 0 < R ∧ R < H ∧ 0 < m0 R ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧ H ≤ r0 rC ∧ Fits w (BitCodec.encode bytes).length
              · obtain ⟨hRpos, hRltH, hptr, hBl, hHC, hF⟩ := hSom
                obtain ⟨hEP, hEC⟩ := blockAt_app hEI (rfl : ([RAMInstr.load rN rX, .bin .add rN rN rONE, .const rSB 0]).length = 3)
                have hLoad3 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
                  [RAMInstr.load rN rX, .bin .add rN rN rONE, .const rSB 0] (o + 1 + 1) hEP) (rfl : _ = 3)).mono'
                  (Pre' := fun c => WrInv w lenR m0 r0 acc [] 256 c ∧ c.data.regs rX = R)
                  (Q' := fun c c' => WrInv w lenR m0 r0 acc [] 256 c' ∧ c'.data.regs rN = m0 R + 1 ∧ c'.data.regs rSB = 0 ∧ c'.data.regs rI = c.data.regs rI)
                  (fun c ⟨hW, hX⟩ => by
                    have hmR : c.data.mem R = m0 R := by rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
                    have hC0 := hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
                    have hpF : Fits w (m0 R + 1) := fits_mono hW.pre.fit (by have := hBl.2.2.1; rw [hC0]; omega)
                    simp [SafeAll, Safe, exec, RAMBinOp.eval, hX, hmR, hW.pre.one, hfit 0 (by decide), hpF])
                  (fun c _ ⟨hW, hX⟩ _ => by
                    have hmR : c.data.mem R = m0 R := by rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
                    let c1 := exec (.load rN rX) c; let c2 := exec (.bin .add rN rN rONE) c1
                    exact ⟨(((hW.set (c' := c1) h13 rN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (m0 R) (by simp [c1, exec, hX, hmR])).set
                        (c' := c2) h13 rN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (m0 R + 1) (by simp [c2, c1, exec, RAMBinOp.eval, hX, hmR, hW.pre.one])).set
                        h13 rSB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) 0 rfl),
                      by simp [execs, exec, RAMBinOp.eval, hX, hmR, hW.pre.one], by simp [execs, exec], by simp [execs, exec]⟩) le_rfl
                obtain ⟨gChk, hChk⟩ := det_param (spec := spec) (w := w) (M := M) (p := p) (o := o + 1 + 1 + 3) (len := 11) (t := 11)
                  (fun d => WrInv w lenR m0 r0 acc [] 256 d ∧ d.data.regs rN = m0 R + 1 ∧ d.data.regs rSB = 0) (fun d => d.data.regs rI)
                  (fun j0 d => WrInv w lenR m0 r0 acc [] 256 d ∧ d.data.regs rN = m0 R + 1 ∧ d.data.regs rSB = 9 * 0 ∧ d.data.regs rI = j0)
                  (fun _ c' => WrInv w lenR m0 r0 acc [] 256 c' ∧ SaltMode w hb H R m0 r0 (some bytes) 0 c')
                  (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, rfl⟩)
                  (fun j0 => let ⟨gN, hN⟩ := saltCheckNext_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 m0 r0 acc [] bytes hb H R 0 256 j0 (o + 1 + 1 + 3) hptr hBl hHC hF (Nat.zero_le _) hEC
                    ⟨gN, hN.mono' (fun _ h => h) (fun _ _ _ hq _ => ⟨hq.1, hq.2.1⟩) le_rfl⟩)
                have hI := det_ite_false (.eq rX rZ)
                  (Pre := fun c => WrInv w lenR m0 r0 acc [] 256 c ∧ c.data.regs rX = R ∧ H ≤ r0 rC ∧
                    Computational.Proofs.WordRAM.Compile.Interface.Repr (S := pqAtomicSig) w sEnc hb H m0 (.opt (.base (AtomicSort.pbytes s))) (some bytes) R)
                  hbrI hjI (DetB.len_eq (det_seq hLoad3 hChk (fun _ _ _ ⟨hW1, hN1, hSB1, _⟩ => ⟨hW1, hN1, hSB1⟩)) (by decide : 3 + 11 = 14))
                  (fun c _ ⟨hW, hX, _⟩ => by simp only [condHolds, decide_eq_false_iff_not, hX, hW.pre.zero]; omega)
                  (fun _ _ ⟨hW, hX, _⟩ => ⟨hW.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl), hX⟩)
                exact ⟨_, DetB.len_eq (hI.mono' (t' := 16) (fun _ h => h)
                  (fun _ _ _ ⟨_, hW', hM'⟩ => ⟨hW'.congr h13 rfl (fun _ _ _ _ _ _ _ => by simp [goto]), hM'.congr (by simp [goto]) (by simp [goto])⟩)
                  (by decide)) (by simp [saltCheckNext_length])⟩
              · exact det_vac_of fun _ ⟨_, _, hHC, hRpos, _, hRleH, hptr, hF, hBl⟩ => hSom ⟨hRpos, by omega, hptr, hBl, hHC, hF⟩
        obtain ⟨gM, hInitM⟩ := hInitMid
        have hCpyM := det_seq hCpy hInitM (fun c _ ⟨hpre, hmr⟩ _ => by
          rcases hmr with ⟨rfl, rfl⟩
          exact ⟨(wrInv_init hpre.wrPre).set (c' := exec (.copy rX rR) c) h13 rX (Or.inl rfl) (c.data.regs rR) rfl,
            by simp [exec, hpre.root], hpre.hpLeC, hpre.repr⟩)
        have hInitAll := DetB.len_eq (det_seq hCpyM hS32 (fun _ _ _ ⟨_, hWM⟩ => hWM)) (by decide : (1 + 17) + 3 = 21)
        obtain ⟨gB, hB⟩ := effSaltBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 hw6 m0 r0 acc salt? hb H R (o + 21 + 1) hBody
        have hLoopDet := det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rI rZ) (SaltInv w hb H R lenR m0 r0 acc salt?) hbrL hjL
          (fun _ _ _ ⟨hj, hI, hW, hM⟩ => ⟨hj, hI, hW.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl), hM.congr rfl rfl⟩)
          (fun _ _ ⟨_, hI0, hW, _⟩ => by simp [condHolds, hI0, hW.pre.zero])
          (fun _ _ _ ⟨_, hIj, hW, _⟩ => by simp only [condHolds, decide_eq_false_iff_not, hIj, hW.pre.zero]; omega) hB 32
        exact ⟨_, DetB.len_eq ((det_seq hInitAll hLoopDet (fun _ _ _ ⟨_, hInv32⟩ => hInv32)).mono' (t' := 6800) (fun _ h => h)
          (fun _ _ _ ⟨_, _, _, hW0, _⟩ hmr => by rcases hmr with ⟨rfl, rfl⟩; exact wrPost_of_inv (hW0.new_eq (effPrefixBits_32_eq salt?)))
          (by decide)) (by simp [effSaltBody_length])⟩)

end EffSaltSer

/-! ## 4. All 19 `PrimQuery` tag serializers (`PTag`, `FirstMsgPTag`, `AuthPTag`) -/

section PrimTagSer

/-- Constructor index (`0..10`) of `PTag` in `PrimQuery`. -/
@[expose] def ptagIdx : PTag → Nat
  | .x25519 => 0
  | .x25519Base => 1
  | .isCanonical => 2
  | .pow8 => 3
  | .sigPkGen => 4
  | .sigSign _ => 5
  | .sigVerify _ => 6
  | .kemKeyGen => 7
  | .kemEncaps => 8
  | .kemDecaps => 9
  | .hkdfDerive96 _ => 10

/-- Constructor index (`11..18`) of `FirstMsgPTag` in `PrimQuery`. -/
@[expose] def fmTagIdx : FirstMsgPTag → Nat
  | .rootCreateChain => 11
  | .chainKdfSeed => 12
  | .chainKdfNext => 13
  | .spqrInitSend _ _ => 14
  | .spqrInitRecv _ _ => 15
  | .deriveMsgKeys _ => 16
  | .aeadEnc _ _ _ => 17
  | .aeadDec _ _ _ => 18

theorem ptagDom_flat (t : PTag) : tyFlat (t.dom (ℓ := 0) (Pt := Empty)) := by
  cases t <;> trivial

theorem ptagDom_noNat (t : PTag) : NoNatTbl (t.dom (ℓ := 0) (Pt := Empty)) := by
  cases t <;> trivial

theorem ptagDom_nodes_le (t : PTag) : tyNodes (t.dom (ℓ := 0) (Pt := Empty)) ≤ 5 := by
  cases t <;> simp [tyNodes]

theorem fmTagDom_flat (t : FirstMsgPTag) : tyFlat t.dom := by
  cases t <;> trivial

theorem fmTagDom_noNat (t : FirstMsgPTag) : NoNatTbl t.dom := by
  cases t <;> trivial

theorem fmTagDom_nodes_le (t : FirstMsgPTag) : tyNodes t.dom ≤ 9 := by
  cases t <;> simp [tyNodes]

theorem ptagIdx_encode_len_le (t : PTag) : (BitCodec.encode (ptagIdx t)).length ≤ 10 := by
  cases t <;> simp [ptagIdx, BitCodec.encode, MainSecurity.natToBits]

theorem fmTagIdx_encode_len_le (t : FirstMsgPTag) :
    (BitCodec.encode (fmTagIdx t)).length ≤ 12 := by
  cases t <;> simp [fmTagIdx, BitCodec.encode, MainSecurity.natToBits]

/-- Native query serializer for handshake primitive tag `t : PTag`. -/
@[expose] def ptagDomSer {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : PTag) :
    NSerI w sEnc lenR (t.dom (ℓ := 0) (Pt := Empty)) [] :=
  nserPrefixed h13 (BitCodec.encode (ptagIdx t))
    (flatSer h13 (t.dom (ℓ := 0) (Pt := Empty)) (ptagDom_flat t) [])

/-- Native query serializer for first-message primitive tag `t : FirstMsgPTag`. -/
@[expose] def fmTagDomSer {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : FirstMsgPTag) : NSerI w sEnc lenR t.dom [] :=
  nserPrefixed h13 (BitCodec.encode (fmTagIdx t))
    (flatSer h13 t.dom (fmTagDom_flat t) [])

/-- Native query serializer for combined 19-tag `AuthPTag`. -/
@[expose] def authPTagDomSer {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    (t : AuthPTag) → NSerI w sEnc lenR t.dom []
  | .inl t => ptagDomSer h13 t
  | .inr t => fmTagDomSer h13 t

theorem ptagDomSer_bits {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : PTag)
    (x : (t.dom (ℓ := 0) (Pt := Empty)).denote) :
    (ptagDomSer (w := w) h13 t).bits x = BitCodec.encode (t.enc (ℓ := 0) (Pt := Empty) x) := by
  cases t with
  | x25519 | kemEncaps | kemDecaps => exact (List.append_assoc _ _ _).symm
  | sigSign _ =>
      show BitCodec.encode 5 ++ (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)) =
        ((BitCodec.encode 5 ++ BitCodec.encode x.1) ++ BitCodec.encode x.2.1) ++ BitCodec.encode x.2.2
      simp only [List.append_assoc]
  | sigVerify _ =>
      show BitCodec.encode 6 ++ (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)) =
        ((BitCodec.encode 6 ++ BitCodec.encode x.1) ++ BitCodec.encode x.2.1) ++ BitCodec.encode x.2.2
      simp only [List.append_assoc]
  | _ => rfl

theorem fmTagDomSer_bits {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : FirstMsgPTag)
    (x : t.dom.denote) :
    (fmTagDomSer (w := w) h13 t).bits x = BitCodec.encode (t.enc x) := by
  cases t with
  | rootCreateChain | spqrInitSend _ _ | spqrInitRecv _ _ => exact (List.append_assoc _ _ _).symm
  | chainKdfSeed | chainKdfNext => rfl
  | deriveMsgKeys _ => rcases x with ⟨_, _ | _⟩ <;> exact (List.append_assoc _ _ _).symm
  | aeadEnc _ _ _ | aeadDec _ _ _ =>
      rcases x with ⟨⟨k, n, c⟩, a, b⟩
      simp only [fmTagDomSer, nserPrefixed, flatSer, nserProd, nserBase, FirstMsgPTag.enc, fmTagIdx,
        msgKeysOfV, BitCodec.encode, SignalPqxdh.NativeCodecs.enc, sEnc, List.append_assoc]

theorem authPTagDomSer_bits {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : AuthPTag)
    (x : t.dom.denote) :
    (authPTagDomSer (w := w) h13 t).bits x = BitCodec.encode (t.enc x) := by
  rcases t with t | t
  · exact ptagDomSer_bits h13 t x
  · exact fmTagDomSer_bits h13 t x

private theorem pref_flat_len_le {S : Sig} [SigCodec S] {w B : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (hf : tyFlat t) (k : Nat)
    (hn : tyNodes t ≤ k) (hB : 12 * pre.length + k * (2 * k + 53) ≤ B) :
    (nserPrefixed (w := w) h13 pre (flatSer h13 t hf [])).len ≤ B := by
  have h1 := flatSer_len_le (w := w) h13 t hf []
  have h2 : tyNodes t * (2 * tyNodes t + 53) ≤ k * (2 * k + 53) := Nat.mul_le_mul hn (by omega)
  simp only [nserPrefixed, List.length_nil, Nat.zero_add] at h1 ⊢; omega

private theorem pref_flat_time_le {S : Sig} [SigCodec S] {w B : Nat} (hw : 0 < w)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (hf : tyFlat t)
    (hno : NoNatTbl t) (k : Nat) (hn : tyNodes t ≤ k)
    (hB : 16 * pre.length + k * (2 * k + 20) ≤ B) (x : t.denote) :
    (nserPrefixed (w := w) h13 pre (flatSer h13 t hf [])).time x ≤
      48 * (t.wordEnc w x).length * w + B := by
  have h1 := flatSer_time_le hw h13 t hf hno [] x
  have h2 : tyNodes t * (2 * tyNodes t + 20) ≤ k * (2 * k + 20) := Nat.mul_le_mul hn (by omega)
  simp only [nserPrefixed, List.length_nil, Nat.zero_add] at h1 ⊢; omega

private theorem pref_flat_time_bits_le {S : Sig} [SigCodec S] {w B : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (hf : tyFlat t) (hno : NoNatTbl t)
    (k : Nat) (hn : tyNodes t ≤ k) (hB : k * (2 * k + 20) ≤ B) (x : t.denote) :
    (nserPrefixed (w := w) h13 pre (flatSer h13 t hf [])).time x ≤
      24 * ((nserPrefixed (w := w) h13 pre (flatSer h13 t hf [])).bits x).length + B := by
  have h1 := flatSer_time_bits_noNat_le' (w := w) h13 t hf hno [] x
  have h2 : tyNodes t * (2 * tyNodes t + 20) ≤ k * (2 * k + 20) := Nat.mul_le_mul hn (by omega)
  simp only [nserPrefixed, List.length_append, List.length_nil, Nat.zero_add] at h1 ⊢; omega

theorem ptagDomSer_len_le {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : PTag) :
    (ptagDomSer (w := w) h13 t).len ≤ 760 :=
  pref_flat_len_le h13 _ _ (ptagDom_flat t) 5 (ptagDom_nodes_le t) (by have := ptagIdx_encode_len_le t; omega)

theorem fmTagDomSer_len_le {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : FirstMsgPTag) :
    (fmTagDomSer (w := w) h13 t).len ≤ 785 :=
  pref_flat_len_le h13 _ _ (fmTagDom_flat t) 9 (fmTagDom_nodes_le t) (by have := fmTagIdx_encode_len_le t; omega)

theorem authPTagDomSer_len_le {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ t : AuthPTag, (authPTagDomSer (w := w) h13 t).len ≤ 785
  | .inl t => le_trans (ptagDomSer_len_le h13 t) (by decide)
  | .inr t => fmTagDomSer_len_le h13 t

theorem sp_nserPrefixed {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (A : NSerI w enc lenR t π) (o : Nat)
    (ho : o + (nserPrefixed h13 pre A).len ≤ N)
    (hA : ∀ o', o' + A.len ≤ N → SmallP N (A.code o')) :
    SmallP N ((nserPrefixed h13 pre A).code o) := by
  simp only [nserPrefixed, smallP_append] at ho ⊢
  exact ⟨sp_wrConstSeq lenR pre o (by omega), hA _ (by omega)⟩

theorem sp_ptagDomSer {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : PTag) (o : Nat)
    (ho : o + (ptagDomSer (w := w) h13 t).len ≤ N) :
    SmallP N ((ptagDomSer (w := w) h13 t).code o) :=
  sp_nserPrefixed h13 _ _ o ho (fun o' ho' => sp_flatSer h13 _ _ [] o' ho')

theorem sp_fmTagDomSer {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : FirstMsgPTag)
    (o : Nat) (ho : o + (fmTagDomSer (w := w) h13 t).len ≤ N) :
    SmallP N ((fmTagDomSer (w := w) h13 t).code o) :=
  sp_nserPrefixed h13 _ _ o ho (fun o' ho' => sp_flatSer h13 _ _ [] o' ho')

theorem sp_authPTagDomSer {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : AuthPTag) (o : Nat), o + (authPTagDomSer (w := w) h13 t).len ≤ N →
      SmallP N ((authPTagDomSer (w := w) h13 t).code o)
  | .inl t, o, ho => sp_ptagDomSer h13 t o ho
  | .inr t, o, ho => sp_fmTagDomSer h13 t o ho

theorem ptagDomSer_time_le {w : Nat} (hw : 0 < w) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : PTag) (x : (t.dom (ℓ := 0) (Pt := Empty)).denote) :
    (ptagDomSer (w := w) h13 t).time x ≤
      48 * ((t.dom (ℓ := 0) (Pt := Empty)).wordEnc w x).length * w + 520 :=
  pref_flat_time_le hw h13 _ _ (ptagDom_flat t) (ptagDom_noNat t) 5 (ptagDom_nodes_le t)
    (by have := ptagIdx_encode_len_le t; omega) x

theorem fmTagDomSer_time_le {w : Nat} (hw : 0 < w) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : FirstMsgPTag) (x : t.dom.denote) :
    (fmTagDomSer (w := w) h13 t).time x ≤ 48 * (t.dom.wordEnc w x).length * w + 540 :=
  pref_flat_time_le hw h13 _ _ (fmTagDom_flat t) (fmTagDom_noNat t) 9 (fmTagDom_nodes_le t)
    (by have := fmTagIdx_encode_len_le t; omega) x

theorem authPTagDomSer_time_le {w : Nat} (hw : 0 < w) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : AuthPTag) (x : t.dom.denote),
      (authPTagDomSer (w := w) h13 t).time x ≤ 48 * (t.dom.wordEnc w x).length * w + 540
  | .inl t, x => le_trans (ptagDomSer_time_le hw h13 t x) (Nat.add_le_add_left (by decide) _)
  | .inr t, x => fmTagDomSer_time_le hw h13 t x

theorem ptagDomSer_time_bits_le {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : PTag) (x : (t.dom (ℓ := 0) (Pt := Empty)).denote) :
    (ptagDomSer (w := w) h13 t).time x ≤
      24 * (BitCodec.encode (t.enc (ℓ := 0) (Pt := Empty) x)).length + 520 := by
  rw [← ptagDomSer_bits (w := w) h13 t x]
  exact pref_flat_time_bits_le h13 _ _ (ptagDom_flat t) (ptagDom_noNat t) 5 (ptagDom_nodes_le t) (by decide) x

theorem fmTagDomSer_time_bits_le {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : FirstMsgPTag) (x : t.dom.denote) :
    (fmTagDomSer (w := w) h13 t).time x ≤ 24 * (BitCodec.encode (t.enc x)).length + 540 := by
  rw [← fmTagDomSer_bits (w := w) h13 t x]
  exact pref_flat_time_bits_le h13 _ _ (fmTagDom_flat t) (fmTagDom_noNat t) 9 (fmTagDom_nodes_le t) (by decide) x

theorem authPTagDomSer_time_bits_le {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : AuthPTag) (x : t.dom.denote),
      (authPTagDomSer (w := w) h13 t).time x ≤ 24 * (BitCodec.encode (t.enc x)).length + 540
  | .inl t, x => le_trans (ptagDomSer_time_bits_le h13 t x) (Nat.add_le_add_left (by decide) _)
  | .inr t, x => fmTagDomSer_time_bits_le h13 t x

end PrimTagSer

/-! ## 5. Uniform `PqIfaceQuerySer` bundle and all 6 PQXDH instances -/

theorem regQ_ge_13 : 13 ≤ regQ.val := by decide

/-- Uniform native query-serializer + `codeQueryN` assembly bundle pairing with
`B : PqIfaceAnsBridge I W` at word size `w`. -/
structure PqIfaceQuerySer {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (w : Nat) where
  ser : (g : I.Tag) → NSerI w sEnc regQ (I.dom g) []
  bits_eq : ∀ g x, (ser g).bits x = BitCodec.encode (B.toQ g x)
  len_le : ∀ g, (ser g).len ≤ 800
  sp_ser : ∀ {N : Nat}, 8 ≤ N → ∀ g o, o + (ser g).len ≤ N → SmallP N ((ser g).code o)
  time_le : ∀ g x, (ser g).time x ≤ 48 * ((I.dom g).wordEnc w x).length * w + 6850
  time_bits_le : ∀ g x, (ser g).time x ≤ 24 * (BitCodec.encode (B.toQ g x)).length + 6850
  cod_pbSmall : ∀ g, layPbSmall (B.codLay g) = true
  desLen_le : ∀ (hw : 0 < w) g, B.desLen w hw g ≤ 310

namespace PqIfaceQuerySer

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
  {B : PqIfaceAnsBridge I W} {w : Nat} (S : PqIfaceQuerySer B w)

/-- Concrete `nwSerCode`-wrapped native query serializer block for tag `g`. -/
@[expose] def serCode (g : I.Tag) (o : Nat) : List (RAMInstr numRegs) :=
  nwSerCode (S.ser g) regX o

/-- Instruction count of `S.serCode g`. -/
@[expose] def serLen (g : I.Tag) : Nat :=
  5 + (S.ser g).len + 5

theorem serCode_length (g : I.Tag) (o : Nat) : (S.serCode g o).length = S.serLen g :=
  Computational.Proofs.WordRAM.Native.SerI.nwSerCode_length (S.ser g) regX o

theorem serLen_le (g : I.Tag) : S.serLen g ≤ 810 := by
  have := S.len_le g; unfold serLen; omega

/-- Tight bit-linear runtime budget of `S.serCode g`. -/
@[expose] def serTime (_ : PqIfaceQuerySer B w) (g : I.Tag) (x : (I.dom g).denote) : Nat :=
  24 * (BitCodec.encode (B.toQ g x)).length + 6860

theorem encode_toQ_length_le (S : PqIfaceQuerySer B w) (g : I.Tag) (x : (I.dom g).denote) :
    (BitCodec.encode (B.toQ g x)).length ≤ 48 * ((I.dom g).wordEnc w x).length * w + 6850 := by
  rw [← S.bits_eq g x]
  exact le_trans ((S.ser g).bits_le_time x) (S.time_le g x)

theorem sp_serCode {N : Nat} (h8 : 8 ≤ N) (hwN : w ≤ N) (g : I.Tag) (o : Nat)
    (ho : o + S.serLen g ≤ N) :
    (S.serCode g o).length = S.serLen g ∧ SmallP N (S.serCode g o) :=
  ⟨S.serCode_length g o,
    sp_nwSerCode (S.ser g) regX o (by omega) hwN ho (S.sp_ser h8 g (o + 5) (by unfold serLen at ho; omega))⟩

theorem sp_desCode (S : PqIfaceQuerySer B w) {N : Nat} (hw : 0 < w) (h8 : 8 ≤ N) (hwN : w ≤ N)
    (g : I.Tag) (o : Nat) (ho : o + B.desLen w hw g ≤ N) :
    (B.desCode w hw g o).length = B.desLen w hw g ∧ SmallP N (B.desCode w hw g o) :=
  ⟨B.desCode_length w hw g o,
    sp_nwCode_pb sEnc hw h8 hwN (B.codLay g) (B.layW w g) (S.cod_pbSmall g) regC regQ regX o ho⟩

/-- **Polymorphic `SerFOK` directly against `BitCodec.encode (B.toQ g x)` on `W.Domain`** (works
for any `spec` and any `M : RAMMacros`, e.g. `RAMMacros.none`). -/
theorem serFOK (hw : 0 < w) (g : I.Tag)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (S.serCode g o)) :
    SerFOK (spec := spec) w M sEnc p o (S.serLen g) hb regX regC regQ (SerKeepN regQ)
      (I.dom g) (S.serTime g)
      (fun n ws x => ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
        n = (BitCodec.encode (B.toQ g x)).length) :=
  nwSer_serFOK_of hw regQ_ge_13 (S.ser g) M p o hb regX
    (fun _ h => h)
    (fun x => by have := S.time_bits_le g x; unfold serTime; omega)
    (fun x => by rw [S.bits_eq g x]; exact ⟨rfl, rfl⟩)
    hc

/-- Native `QueryCode I` assembled with `QueryGN.codeQueryN`, `S.serCode`, `pqLenGuardBlk cap`,
and `B.desCode w hw` (suffix-tight `ndesTD` at `cap`). -/
@[expose] def nativeQueryCode (hw : 0 < w) (cap : Nat) : QueryCode I where
  gQ g := codeQueryN (S.serCode g) (pqLenGuardBlk cap) (B.desCode w hw g) (S.serLen g) 5
  lQ g := S.serLen g + 5 + B.desLen w hw g + 12
  rQ _ := 1
  XQ g x :=
    let Lx := (BitCodec.encode (B.toQ g x)).length + cap
    2 * S.serTime g x + Lx + 4 + ndesSlopeTD (B.codLay g) w cap + 12

/-- **`QueryW N` (`ExtWC`)** for `S.nativeQueryCode hw cap` (`8 ≤ N`, `w ≤ N`, `cap ≤ N`). -/
theorem queryW {N cap : Nat} (hw : 0 < w) (h8 : 8 ≤ N) (hwN : w ≤ N) (hcap : cap ≤ N) :
    QueryW N (S.nativeQueryCode hw cap) where
  primW g := primW_codeQueryN
    (fun o ho => S.sp_serCode h8 hwN g o ho)
    (fun _ ho => sp_pqLenGuardBlk hcap ho)
    (fun o ho => S.sp_desCode hw h8 hwN g o ho)

/-- **`QueryL 1145` (`ExtLC`)** for `S.nativeQueryCode hw cap` (`810 + 5 + 310 + 12 + 6 = 1143`). -/
theorem queryL (hw : 0 < w) (cap : Nat) : QueryL 1145 (S.nativeQueryCode hw cap) where
  len_le g := by
    have hs := S.serLen_le g
    have hd := S.desLen_le hw g
    dsimp only [nativeQueryCode]
    omega

/-- **`QueryR 3` (`ExtRC`)** for `S.nativeQueryCode hw cap`. -/
theorem queryR (hw : 0 < w) (cap : Nat) : QueryR 3 (S.nativeQueryCode hw cap) where
  req_le _ := le_rfl

/-- **Exact `68 * cap` bit-linear upper bound** on `(S.nativeQueryCode hw cap).XQ g x`
(`49 * |encode (B.toQ g x)| + 68 * cap + w + 14300`, via `DesSlope.ndesSlopeTD`). -/
theorem XQ_bits_le (hw : 0 < w) (cap : Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (S.nativeQueryCode hw cap).XQ g x ≤
      49 * (BitCodec.encode (B.toQ g x)).length + 68 * cap + w + 14300 := by
  have htd := B.ndesSlopeTD_le w g cap
  dsimp only [nativeQueryCode, serTime]
  omega

/-- Tight `68 * cap` linear upper bound on `(S.nativeQueryCode hw cap).XQ g x` in
`((I.dom g).wordEnc w x).length * w` and `cap`. -/
theorem XQ_slope_le (hw : 0 < w) (cap : Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (S.nativeQueryCode hw cap).XQ g x ≤
      25872 * ((I.dom g).wordEnc w x).length * w + 68 * cap + w + 3693000 := by
  have hb := S.XQ_bits_le hw cap g x
  have hlen := S.encode_toQ_length_le g x
  have hmul : 49 * (48 * ((I.dom g).wordEnc w x).length * w) ≤
      25872 * ((I.dom g).wordEnc w x).length * w := by
    nlinarith
  omega

/-- Linear upper bound on `(S.nativeQueryCode hw cap).XQ g x` in `((I.dom g).wordEnc w x).length * w`
and `cap`. -/
theorem XQ_le (hw : 0 < w) (cap : Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (S.nativeQueryCode hw cap).XQ g x ≤
      25872 * ((I.dom g).wordEnc w x).length * w + 537 * cap + w + 3693000 :=
  le_trans (S.XQ_slope_le hw cap g x) (by omega)

/-- **Unconditional native `PrimOKC`** on tag `g` under any pull-back compile-wire codecs agreeing
with `B.toQ` and `B.codLay` and decoding `(g, x)` back to `(g, x)`. -/
theorem primOKC {O : Ops pqAtomicSig} {cap : Nat} {M : RAMMacros}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (hcap : Fits w cap) (g : I.Tag)
    (hencQ : ∀ x, BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) =
      BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++
          layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, [])) :
    PrimOKC (O := O) w M sEnc (B.nativeAnsA cap)
      ((S.nativeQueryCode hw cap).gQ g)
      ((S.nativeQueryCode hw cap).lQ g)
      ((S.nativeQueryCode hw cap).rQ g)
      (fun _ => Comp.query g (.var .zero))
      ((S.nativeQueryCode hw cap).XQ g) := by
  have h0 := B.queryPrimOKN_of_ser (O := O) (M := M) hw hcap g hsplit
    (S.serCode_length g) serKeepN_regFp_regQ
    (fun p o hb hblk => S.serFOK hw g M p o hb hblk)
    (fun _ _ x ⟨hws, hn⟩ => by rw [hencQ x]; exact ⟨hws, hn⟩)
    hdec
  exact Computational.Proofs.WordRAM.Compile.QueryG.PrimOKC.mono_time h0 (fun x => by
    dsimp only [nativeQueryCode]
    rw [hencQ x])

end PqIfaceQuerySer

/-! ### Concrete `PqIfaceQuerySer` instances for all 6 PQXDH interfaces -/

theorem ptagLay_pbSmall (t : PTag) :
    layPbSmall (Computational.Proofs.WordRAM.Native.PqLay.ptagLay (ℓ := 0) (Pt := Empty) t) =
      true := by
  cases t <;> rfl

theorem fmTagLay_pbSmall (t : FirstMsgPTag) :
    layPbSmall (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay t) = true := by
  cases t <;> rfl

theorem authPTagLay_pbSmall (t : AuthPTag) :
    layPbSmall (Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay t) = true := by
  rcases t with t | t
  · exact ptagLay_pbSmall t
  · exact fmTagLay_pbSmall t

theorem ptagLay_desLen_le (t : PTag) :
    layDesLen (Computational.Proofs.WordRAM.Native.PqLay.ptagLay (ℓ := 0) (Pt := Empty) t) ≤
      301 := by
  cases t <;> simp [Computational.Proofs.WordRAM.Native.PqLay.ptagLay,
    Computational.Proofs.WordRAM.Native.PqLay.pbLay, layDesLen, cpFrameLen]

theorem fmTagLay_desLen_le (t : FirstMsgPTag) :
    layDesLen (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay t) ≤ 301 := by
  cases t <;> simp [Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay,
    Computational.Proofs.WordRAM.Native.PqAnsBridge.msgKeysLay,
    Computational.Proofs.WordRAM.Native.PqLay.pbLay, layDesLen, cpFrameLen]

theorem authPTagLay_desLen_le (t : AuthPTag) :
    layDesLen (Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay t) ≤ 301 := by
  rcases t with t | t
  · exact ptagLay_desLen_le t
  · exact fmTagLay_desLen_le t

theorem desLen_le_of_lay {w : Nat} (hw : 0 < w) {t : Ty pqAtomicSig} (L : Lay t)
    (hL : LayW w L) (hpb : layPbSmall L = true) (h : layDesLen L ≤ 301) :
    8 + (ndes w sEnc hw L hL).len + 1 ≤ 310 := by
  rw [ndes_len_eq_layDesLen sEnc hw L hL hpb]; omega

theorem pbLay64_desLen_le : layDesLen (PqLay.pbLay (ℓ := 0) (Pt := Empty) 64) ≤ 301 := by decide
theorem pbLay32_desLen_le : layDesLen (PqLay.pbLay (ℓ := 0) (Pt := Empty) 32) ≤ 301 := by decide
theorem msgKeysLay_desLen_le : layDesLen PqAnsBridge.msgKeysLay ≤ 301 := by decide
theorem boolLay_desLen_le : layDesLen (Lay.bool : Lay (.bool : Ty pqAtomicSig)) ≤ 301 := by decide

/-- **1. `pqPrimIface` native query serializer (`0 < w`).** -/
@[expose] def pqPrimQuerySer {w : Nat} (hw : 0 < w) : PqIfaceQuerySer pqPrimAnsBridge w where
  ser t := ptagDomSer regQ_ge_13 t
  bits_eq t x := ptagDomSer_bits regQ_ge_13 t x
  len_le t := le_trans (ptagDomSer_len_le regQ_ge_13 t) (by decide)
  sp_ser _ t o ho := sp_ptagDomSer regQ_ge_13 t o ho
  time_le t x := le_trans (ptagDomSer_time_le hw regQ_ge_13 t x) (Nat.add_le_add_left (by decide) _)
  time_bits_le t x := le_trans (ptagDomSer_time_bits_le regQ_ge_13 t x) (Nat.add_le_add_left (by decide) _)
  cod_pbSmall := ptagLay_pbSmall
  desLen_le hw' t := desLen_le_of_lay hw' _ _ (ptagLay_pbSmall t) (ptagLay_desLen_le t)

/-- Challenger query serializer on `sigAndDdhOracle` (prefixed with `[true]` for `Sum.inr`). -/
@[expose] def sigDdhChalSer {w : Nat} :
    (c : ℕ+ ⊕ Unit) → NSerI w sEnc regQ (sigAndDdhOracle.dom c) []
  | .inl m =>
      nserPrefixed regQ_ge_13 [true, false] (nserBase (S := pqAtomicSig) regQ_ge_13 (AtomicSort.pbytes m) [])
  | .inr () => nserPrefixed regQ_ge_13 [true, true]
      (flatSer regQ_ge_13 (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ [])

theorem sigDdhChalSer_bits {w : Nat} :
    ∀ (c : ℕ+ ⊕ Unit) (x : (sigAndDdhOracle.dom c).denote),
      (sigDdhChalSer (w := w) c).bits x =
        BitCodec.encode (Sum.inr (sigAndDdhOracle.enc c x) : (primSpec + sigAndDdhSpec).Domain)
  | .inl _, _ => rfl
  | .inr (), ⟨_, _, _⟩ => rfl

theorem sigDdhChalSer_len_le {w : Nat} : ∀ c : ℕ+ ⊕ Unit, (sigDdhChalSer (w := w) c).len ≤ 800
  | .inl _ => by simp [sigDdhChalSer, nserPrefixed, nserBase, navCode, navSteps]
  | .inr () => pref_flat_len_le regQ_ge_13 [true, true] (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ 5 le_rfl (by decide)

theorem sp_sigDdhChalSer {w N : Nat} :
    ∀ (c : ℕ+ ⊕ Unit) (o : Nat), o + (sigDdhChalSer (w := w) c).len ≤ N →
      SmallP N ((sigDdhChalSer (w := w) c).code o)
  | .inl m, o, ho => sp_nserPrefixed regQ_ge_13 [true, false] _ o ho (fun o' ho' => sp_flatSer (S := pqAtomicSig) regQ_ge_13 (.base (AtomicSort.pbytes m)) trivial [] o' ho')
  | .inr (), o, ho => sp_nserPrefixed regQ_ge_13 [true, true] _ o ho (fun o' ho' => sp_flatSer regQ_ge_13 (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ [] o' ho')

theorem sigDdhChalSer_time_le {w : Nat} (hw : 0 < w) :
    ∀ (c : ℕ+ ⊕ Unit) (x : (sigAndDdhOracle.dom c).denote),
      (sigDdhChalSer (w := w) c).time x ≤ 48 * ((sigAndDdhOracle.dom c).wordEnc w x).length * w + 6850
  | .inl m, msg => pref_flat_time_le (S := pqAtomicSig) hw regQ_ge_13 [true, false] (.base (AtomicSort.pbytes m)) trivial trivial 1 le_rfl (by decide) msg
  | .inr (), x => pref_flat_time_le hw regQ_ge_13 [true, true] (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩ 5 le_rfl (by decide) x

theorem sigDdhChalSer_time_bits_le {w : Nat} :
    ∀ (c : ℕ+ ⊕ Unit) (x : (sigAndDdhOracle.dom c).denote),
      (sigDdhChalSer (w := w) c).time x ≤
        24 * (BitCodec.encode (Sum.inr (sigAndDdhOracle.enc c x) : (primSpec + sigAndDdhSpec).Domain)).length + 6850
  | .inl m, msg => by
      rw [← sigDdhChalSer_bits (w := w) (.inl m) msg]
      exact pref_flat_time_bits_le (S := pqAtomicSig) regQ_ge_13 [true, false] (.base (AtomicSort.pbytes m)) trivial trivial 1 le_rfl (by decide) msg
  | .inr (), x => by
      rw [← sigDdhChalSer_bits (w := w) (.inr ()) x]
      exact pref_flat_time_bits_le regQ_ge_13 [true, true] (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩ 5 le_rfl (by decide) x

theorem prefFalse_authLen {w : Nat} (t : AuthPTag) :
    (nserPrefixed regQ_ge_13 [false] (authPTagDomSer (w := w) regQ_ge_13 t)).len ≤ 800 := by
  have := authPTagDomSer_len_le (w := w) regQ_ge_13 t; dsimp [nserPrefixed]; omega

theorem prefFalse_authTime {w : Nat} (hw : 0 < w) (t : AuthPTag) (x : t.dom.denote) :
    (nserPrefixed regQ_ge_13 [false] (authPTagDomSer (w := w) regQ_ge_13 t)).time x ≤
      48 * (t.dom.wordEnc w x).length * w + 6850 := by
  have := authPTagDomSer_time_le hw regQ_ge_13 t x; dsimp [nserPrefixed]; omega

theorem prefFalse_authTimeBits {w : Nat} (t : AuthPTag) (x : t.dom.denote) :
    (nserPrefixed regQ_ge_13 [false] (authPTagDomSer (w := w) regQ_ge_13 t)).time x ≤
      24 * (false :: BitCodec.encode (t.enc x)).length + 6850 := by
  have := authPTagDomSer_time_bits_le (w := w) regQ_ge_13 t x
  change 16 * 1 + (authPTagDomSer (w := w) regQ_ge_13 t).time x ≤ _
  simp only [List.length_cons]; omega

/-- **2. `pqSigAndDdhIface` native query serializer (`0 < w`).** -/
@[expose] def pqSigDdhQuerySer {w : Nat} (hw : 0 < w) : PqIfaceQuerySer pqSigDdhAnsBridge w where
  ser
    | .inl t => nserPrefixed regQ_ge_13 [false] (ptagDomSer regQ_ge_13 t)
    | .inr (.inl m) => sigDdhChalSer (.inl m)
    | .inr (.inr ()) => sigDdhChalSer (.inr ())
  bits_eq
    | .inl t, x => congrArg (false :: ·) (ptagDomSer_bits regQ_ge_13 t x)
    | .inr (.inl m), x => sigDdhChalSer_bits (.inl m) x
    | .inr (.inr ()), x => sigDdhChalSer_bits (.inr ()) x
  len_le
    | .inl t => by have := ptagDomSer_len_le (w := w) regQ_ge_13 t; dsimp [nserPrefixed]; omega
    | .inr (.inl m) => sigDdhChalSer_len_le (.inl m)
    | .inr (.inr ()) => sigDdhChalSer_len_le (.inr ())
  sp_ser _
    | .inl t, o, ho => sp_nserPrefixed regQ_ge_13 [false] _ o ho (fun o' ho' => sp_ptagDomSer regQ_ge_13 t o' ho')
    | .inr (.inl m), o, ho => sp_sigDdhChalSer (.inl m) o ho
    | .inr (.inr ()), o, ho => sp_sigDdhChalSer (.inr ()) o ho
  time_le
    | .inl t, x => by have := ptagDomSer_time_le hw regQ_ge_13 t x; dsimp [nserPrefixed]; omega
    | .inr (.inl m), x => sigDdhChalSer_time_le hw (.inl m) x
    | .inr (.inr ()), x => sigDdhChalSer_time_le hw (.inr ()) x
  time_bits_le
    | .inl t, x => by
        have := ptagDomSer_time_bits_le (w := w) regQ_ge_13 t x
        change 16 * 1 + _ ≤ 24 * (false :: BitCodec.encode _).length + 6850
        simp only [List.length_cons]; omega
    | .inr (.inl m), x => sigDdhChalSer_time_bits_le (.inl m) x
    | .inr (.inr ()), x => sigDdhChalSer_time_bits_le (.inr ()) x
  cod_pbSmall | .inl t => ptagLay_pbSmall t | .inr (.inl _) | .inr (.inr ()) => rfl
  desLen_le hw'
    | .inl t => desLen_le_of_lay hw' _ _ (ptagLay_pbSmall t) (ptagLay_desLen_le t)
    | .inr (.inl _) => desLen_le_of_lay hw' _ _ rfl pbLay64_desLen_le
    | .inr (.inr ()) => desLen_le_of_lay hw' _ _ rfl boolLay_desLen_le

/-- **3. `pqAuthPrimIface` native query serializer (`0 < w`).** -/
@[expose] def pqAuthPrimQuerySer {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySer pqAuthPrimAnsBridge w where
  ser t := authPTagDomSer regQ_ge_13 t
  bits_eq t x := authPTagDomSer_bits regQ_ge_13 t x
  len_le t := le_trans (authPTagDomSer_len_le regQ_ge_13 t) (by decide)
  sp_ser _ t o ho := sp_authPTagDomSer regQ_ge_13 t o ho
  time_le t x := le_trans (authPTagDomSer_time_le hw regQ_ge_13 t x) (Nat.add_le_add_left (by decide) _)
  time_bits_le t x := le_trans (authPTagDomSer_time_bits_le regQ_ge_13 t x) (Nat.add_le_add_left (by decide) _)
  cod_pbSmall := authPTagLay_pbSmall
  desLen_le hw' t := desLen_le_of_lay hw' _ _ (authPTagLay_pbSmall t) (authPTagLay_desLen_le t)

/-- **4. `pqAuthSigAndDdhIface` native query serializer (`0 < w`).** -/
@[expose] def pqAuthSigDdhQuerySer {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySer pqAuthSigDdhAnsBridge w where
  ser
    | .inl t => nserPrefixed regQ_ge_13 [false] (authPTagDomSer regQ_ge_13 t)
    | .inr c => sigDdhChalSer c
  bits_eq | .inl t, x => congrArg (false :: ·) (authPTagDomSer_bits regQ_ge_13 t x) | .inr c, x => sigDdhChalSer_bits c x
  len_le | .inl t => prefFalse_authLen t | .inr c => sigDdhChalSer_len_le c
  sp_ser _
    | .inl t, o, ho => sp_nserPrefixed regQ_ge_13 [false] _ o ho (fun o' ho' => sp_authPTagDomSer regQ_ge_13 t o' ho')
    | .inr c, o, ho => sp_sigDdhChalSer c o ho
  time_le | .inl t, x => prefFalse_authTime hw t x | .inr c, x => sigDdhChalSer_time_le hw c x
  time_bits_le | .inl t, x => prefFalse_authTimeBits t x | .inr c, x => sigDdhChalSer_time_bits_le c x
  cod_pbSmall | .inl t => authPTagLay_pbSmall t | .inr (.inl _) | .inr (.inr ()) => rfl
  desLen_le hw'
    | .inl t => desLen_le_of_lay hw' _ _ (authPTagLay_pbSmall t) (authPTagLay_desLen_le t)
    | .inr (.inl _) => desLen_le_of_lay hw' _ _ rfl pbLay64_desLen_le
    | .inr (.inr ()) => desLen_le_of_lay hw' _ _ rfl boolLay_desLen_le

/-- **5. `pqPrfMkIface` native query serializer (`6 ≤ w`, using `effSalt32Ser` on `.inr s`).** -/
@[expose] def pqPrfMkQuerySer {w : Nat} (hw6 : 6 ≤ w) : PqIfaceQuerySer pqPrfMkAnsBridge w where
  ser
    | .inl t => nserPrefixed regQ_ge_13 [false] (authPTagDomSer regQ_ge_13 t)
    | .inr s => nserPrefixed regQ_ge_13 [true] (effSalt32Ser regQ_ge_13 hw6 s)
  bits_eq | .inl t, x => congrArg (false :: ·) (authPTagDomSer_bits regQ_ge_13 t x) | .inr _, _ => rfl
  len_le | .inl t => prefFalse_authLen t | .inr _ => by change 12 * 1 + 285 ≤ 800; decide
  sp_ser h8
    | .inl t, o, ho => sp_nserPrefixed regQ_ge_13 [false] _ o ho (fun o' ho' => sp_authPTagDomSer regQ_ge_13 t o' ho')
    | .inr _, o, ho => sp_nserPrefixed regQ_ge_13 [true] _ o ho (fun o' ho' => sp_effSaltCode regQ h8 ho')
  time_le | .inl t, x => prefFalse_authTime (by omega) t x | .inr _, _ => by dsimp [nserPrefixed, effSalt32Ser]; omega
  time_bits_le | .inl t, x => prefFalse_authTimeBits t x | .inr _, _ => by dsimp [nserPrefixed, effSalt32Ser]; omega
  cod_pbSmall | .inl t => authPTagLay_pbSmall t | .inr _ => rfl
  desLen_le hw'
    | .inl t => desLen_le_of_lay hw' _ _ (authPTagLay_pbSmall t) (authPTagLay_desLen_le t)
    | .inr _ => desLen_le_of_lay hw' _ _ rfl msgKeysLay_desLen_le

/-- **6. `pqPrfHmacIface` native query serializer (`0 < w`).** -/
@[expose] def pqPrfHmacQuerySer {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySer pqPrfHmacAnsBridge w where
  ser
    | .inl t => nserPrefixed regQ_ge_13 [false] (authPTagDomSer regQ_ge_13 t)
    | .inr m => nserPrefixed regQ_ge_13 [true] (nserBase (S := pqAtomicSig) regQ_ge_13 (AtomicSort.pbytes m) [])
  bits_eq | .inl t, x => congrArg (false :: ·) (authPTagDomSer_bits regQ_ge_13 t x) | .inr _, _ => rfl
  len_le | .inl t => prefFalse_authLen t | .inr _ => by change 12 * 1 + (1 + 28) ≤ 800; decide
  sp_ser _
    | .inl t, o, ho => sp_nserPrefixed regQ_ge_13 [false] _ o ho (fun o' ho' => sp_authPTagDomSer regQ_ge_13 t o' ho')
    | .inr m, o, ho => sp_nserPrefixed regQ_ge_13 [true] _ o ho (fun o' ho' =>
        sp_flatSer (S := pqAtomicSig) regQ_ge_13 (.base (AtomicSort.pbytes m)) trivial [] o' ho')
  time_le
    | .inl t, x => prefFalse_authTime hw t x
    | .inr m, msg => by
        have hf : (nserBase (S := pqAtomicSig) (w := w) regQ_ge_13 (AtomicSort.pbytes m) []).time msg ≤
            48 * ((pqPrfHmacIface.dom (.inr m)).wordEnc w msg).length * w + 1 * (2 * (0 + 1) + 20) :=
          flatSer_time_le (S := pqAtomicSig) hw regQ_ge_13 (.base (AtomicSort.pbytes m)) trivial trivial [] msg
        change 16 * 1 + (nserBase (S := pqAtomicSig) (w := w) regQ_ge_13 (AtomicSort.pbytes m) []).time msg ≤ _
        omega
  time_bits_le
    | .inl t, x => prefFalse_authTimeBits t x
    | .inr m, msg => by
        have := flatSer_time_bits_noNat_le' (S := pqAtomicSig) (w := w) regQ_ge_13
          (.base (AtomicSort.pbytes m)) trivial trivial [] msg
        change 16 * 1 + _ ≤ 24 * (true :: (flatSer (S := pqAtomicSig) (w := w) regQ_ge_13
          (.base (AtomicSort.pbytes m)) trivial []).bits msg).length + 6850
        simp only [List.length_cons, List.length_nil, Nat.zero_add, tyNodes, flatSer] at this ⊢; omega
  cod_pbSmall | .inl t => authPTagLay_pbSmall t | .inr _ => rfl
  desLen_le hw'
    | .inl t => desLen_le_of_lay hw' _ _ (authPTagLay_pbSmall t) (authPTagLay_desLen_le t)
    | .inr _ => desLen_le_of_lay hw' _ _ rfl pbLay32_desLen_le

end Computational.Proofs.WordRAM.Native.PqQuerySer
