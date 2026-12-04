/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkSessQuery  -- proof-setup: allow-public-import mkCapTagEntry, NSerI, and WireBij appear in exported PrimW / length lemmas
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import sLayPtPlainLen and PrimW appear in exported lemma statements
import Computational.Proofs.WordRAM.Session.KSerSmall

/-!
# `mkCapTagEntry` caps (#22)

**Not trusted.** Proof-side only.

Generic `PrimW` / `lQ` / `rQ` facts about `SpkSessQuery.mkCapTagEntry` (the per-tag tuple of the
tight `sessCoinBaseQueryCodeTight` / `sessBasePtPrfQueryCodeTight` codes), plus closed length
facts for the non-flat `.spqrChainAddEpoch` domain serializer and its codomain.
-/

public section

set_option autoImplicit false

open OracleSpec
open MainSecurity (BitCodec)
open MainSecurity (natToBits)
open ReductionDsl (B BV256 Iface Ty U32 U64 atomicSig spqrParamsT spqrPrevEntryT)
open SessionPrim (SessOp curveOpList grpOpList spqrOpList symOpList)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqQuerySer (primW_codeQueryN sp_nwSerCode)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (regQ_ge13 sessDomSer sessDomTy sessOpFlat
  sessOpTagBits sessOpTagBits_eq)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen flatSerLen
  prefixedFlatSer_len_eq sLayPtDesLen_eq sLayPtPlainLen sessSmallOp sp_sLayPtDesCode)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (KSerI kFlatSer kserBase
  kserListGen kserListInner kserListOuter kserOpt kserPrefixed kserProd navCodeK
  navStepK spqrChainAddEpochDomSer spqrChainKSer spqrDirKSer spqrEpochLinkKSer)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (mkCapTagEntry)

namespace Computational.Proofs.WordRAM.Session.SessCapTagEntry

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
  {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
  {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}

/-- **`PrimW N` for `mkCapTagEntry`**, given a small domain serializer and `cap ≤ N`. -/
theorem primW_mkCapTagEntry (B : WireBij T J) {w N : ℕ} (hw0 : 0 < w) (hwN : w ≤ N)
    (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) {g : J.Tag} {cap : ℕ}
    (hcap : cap ≤ N) (S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) [])
    (hS0 : ∀ o, o + S0.len ≤ N → SmallP N (S0.code o)) (hcod : (J.cod g).NoTbl) :
    PrimW N (mkCapTagEntry B w hw0 cap S0 hcod).1 (mkCapTagEntry B w hw0 cap S0 hcod).2.1
      (mkCapTagEntry B w hw0 cap S0 hcod).2.2.1 :=
  primW_codeQueryN
    (fun o ho => ⟨nwSerCode_length _ regX o,
      sp_nwSerCode _ regX o (by omega) hwN ho (hS0 (o + 5) (by omega))⟩)
    (fun _ ho => sp_pqLenGuardBlk hcap ho)
    (fun o ho => ⟨sLayPtDesCode_length w hw0 _ hcod o,
      sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ hcod o ho⟩)

/-- Closed `lQ` of `mkCapTagEntry`. -/
theorem mkCapTagEntry_lQ (B : WireBij T J) {w : ℕ} (hw0 : 0 < w) {g : J.Tag} (cap : ℕ)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) []) (hcod : (J.cod g).NoTbl) :
    (mkCapTagEntry B w hw0 cap S0 hcod).2.1 =
      (5 + S0.len + 5) + 5 + (8 + sLayPtPlainLen (J.cod g) + 1) + 12 := by
  dsimp only [mkCapTagEntry]
  rw [sLayPtDesLen_eq]

/-- `rQ` of `mkCapTagEntry` is `1`. -/
theorem mkCapTagEntry_rQ (B : WireBij T J) {w : ℕ} (hw0 : 0 < w) {g : J.Tag} (cap : ℕ)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) []) (hcod : (J.cod g).NoTbl) :
    (mkCapTagEntry B w hw0 cap S0 hcod).2.2.1 = 1 := rfl

private theorem flatMap_two_length : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
        flatMap_two_length bs]
      omega

private theorem natToBits_len_le : ∀ k n : ℕ, n < 2 ^ k → (natToBits n).length ≤ k
  | _, 0, _ => by simp [natToBits]
  | 0, n + 1, h => by omega
  | k + 1, n + 1, h => by
      rw [natToBits, List.length_cons]
      have hdiv : (n + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      exact Nat.succ_le_succ (natToBits_len_le k ((n + 1) / 2) hdiv)

private theorem encode_nat_len_le {n k : ℕ} (h : n < 2 ^ k) :
    (BitCodec.encode n).length ≤ 2 * k + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * k + 2
  rw [List.length_append, flatMap_two_length]
  have := natToBits_len_le k n h
  simp only [List.length_cons, List.length_nil]
  omega

private theorem findIdx_go_le {α : Type} (p : α → Bool) :
    ∀ (l : List α) (acc : ℕ), List.findIdx.go p l acc ≤ acc + l.length
  | [], acc => by simp [List.findIdx.go]
  | _ :: l, acc => by
      simp only [List.findIdx.go, List.length_cons]
      split
      · omega
      · have := findIdx_go_le p l (acc + 1); omega

private theorem idxOf_le_length {α : Type} [BEq α] (a : α) (l : List α) :
    l.idxOf a ≤ l.length := by
  simpa [List.idxOf, List.findIdx] using findIdx_go_le (· == a) l 0

/-- Tag-bit length bound (`≤ 76`) for every `sessSmallOp` op (copied from the private
`Fig8PhaseCodecs.sessOpTagBits_len_le`). -/
theorem sessOpTagBits_len_le_of_small (o : SessOp) (hs : sessSmallOp o = true) :
    (sessOpTagBits o).length ≤ 76 := by
  rw [sessOpTagBits_eq]
  rcases o with o | o | o | _ | _ | o | _
  · have h0 : (BitCodec.encode (0 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : symOpList.idxOf o + 1 < 2 ^ 4 := by
      have := idxOf_le_length o symOpList
      have hL : symOpList.length = 10 := rfl
      omega
    have hi : (BitCodec.encode (symOpList.idxOf o + 1)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    cases o with
    | hmacSha256Op w =>
        have hw : w.1 < 2 ^ 32 := of_decide_eq_true hs
        have hz : (BitCodec.encode (0 : Nat)).length ≤ 2 := encode_nat_len_le (k := 0) (by decide)
        have hwB : (BitCodec.encode (w : Nat)).length ≤ 66 := encode_nat_len_le (k := 32) hw
        change (BitCodec.encode (0 : Nat) ++
          (BitCodec.encode (0 : Nat) ++ BitCodec.encode (w : Nat))).length ≤ 76
        rw [List.length_append, List.length_append]
        omega
    | _ =>
        change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (_ + 1)).length ≤ 76
        rw [List.length_append]
        omega
  · have h1 : (BitCodec.encode (1 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : grpOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length o grpOpList
      have hL : grpOpList.length = 8 := rfl
      omega
    have hi : (BitCodec.encode (grpOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (grpOpList.idxOf o)).length ≤ 76
    rw [List.length_append]
    omega
  · have h2 : (BitCodec.encode (2 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : spqrOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length o spqrOpList
      have hL : spqrOpList.length = 12 := rfl
      omega
    have hi : (BitCodec.encode (spqrOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (spqrOpList.idxOf o)).length ≤ 76
    rw [List.length_append]
    omega
  · exact (encode_nat_len_le (n := 3) (k := 3) (by decide)).trans (by omega)
  · exact (encode_nat_len_le (n := 4) (k := 3) (by decide)).trans (by omega)
  · have h5 : (BitCodec.encode (5 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
    have hidx : curveOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length o curveOpList
      have hL : curveOpList.length = 2 := rfl
      omega
    have hi : (BitCodec.encode (curveOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le (k := 4) hidx
    change (BitCodec.encode (5 : Nat) ++ BitCodec.encode (curveOpList.idxOf o)).length ≤ 76
    rw [List.length_append]
    omega
  · exact (encode_nat_len_le (n := 6) (k := 3) (by decide)).trans (by omega)

omit [Zero Pt] in
/-- Code length of a flat `sessDomSer` (any prefix). -/
theorem sessDomSer_len_eq' (w : ℕ) (pre : List Bool) (o : SessOp) (ho : sessOpFlat o = true) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho).len =
      12 * (pre ++ sessOpTagBits o).length + flatSerLen (sessDomTy ℓ Pt o) [] :=
  prefixedFlatSer_len_eq regQ_ge13 (pre ++ sessOpTagBits o) _ _

omit [Zero Pt] in
/-- Code length of the `.spqrChainAddEpoch` domain serializer (any prefix). -/
theorem spqrChainAddEpochDomSer_len_eq (w : ℕ) (pre : List Bool) :
    (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre).len =
      20 * (pre.length + (sessOpTagBits (.spqr .spqrChainAddEpoch)).length) + 1252 := by
  simp only [spqrChainAddEpochDomSer, KSerI.toNSerI, kserPrefixed, kserProd, kserOpt,
    KSerI.liftLvl, kserListOuter, kserListInner, kserListGen, spqrChainKSer, spqrEpochLinkKSer,
    spqrDirKSer, U32, U64, B, BV256, spqrPrevEntryT, spqrParamsT, kFlatSer, kserBase,
    navCodeK, List.length_append, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, navStepK]

omit [BitCodec Pt] [Zero Pt] in
/-- Plain layout length of the `.spqrChainAddEpoch` codomain. -/
theorem spqrChainAddEpoch_cod_plainLen :
    sLayPtPlainLen (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt .spqrChainAddEpoch) = 1205 := by
  dsimp only [ReductionDsl.AtomicSpqrKemOp.cod, ReductionDsl.spqrChainT,
    ReductionDsl.spqrEpochLinkT, ReductionDsl.spqrDirT, ReductionDsl.spqrPrevEntryT,
    ReductionDsl.spqrParamsT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64,
    ReductionDsl.BV256, sLayPtPlainLen, aSortDesLen]

end Computational.Proofs.WordRAM.Session.SessCapTagEntry
