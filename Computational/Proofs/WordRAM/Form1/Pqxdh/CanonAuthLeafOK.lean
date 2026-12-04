/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenB  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Canonicalizer + `reSampC` `compFitsW` transfer for all four `Auth` interfaces (`CanonAuthLeafOK`)

Untrusted, proof-side only.

Extends `CanonSigDdhLeafOK` across **all 19 `AuthPTag`s** (including the 4 `FirstMsgPTag`
codomain-widening tags: `spqrInitSend`, `spqrInitRecv`, `aeadEnc`, `aeadDec`) and **all 4 `Auth`
interfaces** under per-tag answer guards `nativeAnsAG B capG` (uniform `nativeAnsA cap` is the
constant instance `capG := fun _ => cap`):

1. **`pqAuthPrimIface` (`ck`, `shcr`, `cpa`)** — `compFitsW_canonAuthPrimReSamp`
2. **`pqAuthSigAndDdhIface` (`Auth.sig`, `Auth.gdh`)** — `compFitsW_canonAuthSigDdhReSamp`
3. **`pqPrfMkIface` (`Auth.mk`)** — `compFitsW_canonPrfMkReSamp` (`AuthPrfMkArgLen N`, covering
   `canonSaltE s W.prfMk e`)
4. **`pqPrfHmacIface` (`Auth.int`)** — `compFitsW_canonPrfHmacReSamp` (`AuthPrfHmacArgLen N`,
   covering `widenPBE m W.hmac e`)

Also provides:
* Matching `gsupp` subset transfers (`gsupp_canon{AuthPrim,AuthSigDdh,PrfMk,PrfHmac}ReSamp_subset`)
* Uniform-cap specializations (`*_const` at `B.nativeAnsA cap`)
* Strictly parametric `WidenRoom w N` (+ Regime A `w = 64` and Regime B `w = 192` witness lemmas
  at `2^17`, `2^18`, `2^23`, `2^50`, `2^175`)
* Query-local static byte-bound checkers `compQB_{authPrim,authSigDdh,prfMk,prfHmac}` + soundness
* `AuthPTagArgLen → AuthDomShort` (plus `AuthSigDdhDomShort`, `AuthMkDomShort`, `AuthHmDomShort`)
  implications under explicit 32-byte `spqrInitSend`/`spqrInitRecv` key/rand guards.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Env Expr Iface Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface
  pqPrfMkIface)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  CanonWidths PBT PrfHmacTagInRange PrfMkTagInRange ansBridgeReSamp canonAuthPTag
  canonAuthPTagQuery canonAuthPrimC canonAuthSigDdhC canonAuthSigDdhQuery canonPrfHmacC
  canonPrfHmacQuery canonPrfMkC canonPrfMkQuery canonSaltE fit32VarE widenPBE widenPBE_eval
  zero32E)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (CompSim compFitsW_reSampC
  gsupp_coins_eq gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen
  AuthSigDdhArgLen WidenRoom compSim_mapQueryComp_inL exprFitsW_widenAeadDom
  exprFitsW_widenDmkDom exprFitsW_widenPBE exprFitsW_widenSigDom exprFitsW_widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort AuthMkDomShort
  AuthSigDdhDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenB (LB envOK_nil exprLB exprLB_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_opt_none layEnc_opt_some)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge authPTagLay fmTagLay
  pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (pbLay)

/-! ## 1. Argument byte-length predicates and canonical tag maps -/

/-- Byte-length cap `B` on `pqPrfMkIface` query arguments (`AuthPTagArgLen B` on `.inl t`,
and optional salt length `≤ B` on `.inr s` for `canonSaltE s W.prfMk e`). -/
@[expose] def AuthPrfMkArgLen (B : ℕ) :
    (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → Prop
  | .inl t, x => AuthPTagArgLen B t x
  | .inr _, x => match x with
    | none => True
    | some bs => bs.length ≤ B

/-- Canonical tag map on `pqAuthSigAndDdhIface`. -/
@[expose] def canonAuthSigDdhTag (W : CanonWidths) :
    pqAuthSigAndDdhIface.Tag → pqAuthSigAndDdhIface.Tag
  | .inl t => .inl (canonAuthPTag W t)
  | .inr (.inl _) => .inr (.inl W.sig)
  | .inr (.inr ()) => .inr (.inr ())

/-- Canonical tag map on `pqPrfMkIface`. -/
@[expose] def canonPrfMkTag (W : CanonWidths) : pqPrfMkIface.Tag → pqPrfMkIface.Tag
  | .inl t => .inl (canonAuthPTag W t)
  | .inr _ => .inr W.prfMk

/-- Constant `nativeAnsA cap` is definitionally `nativeAnsAG B (fun _ => cap)`. -/
theorem nativeAnsAG_const_eq {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (cap : ℕ) :
    nativeAnsAG B (fun _ => cap) = B.nativeAnsA cap := rfl

/-- `ansBridgeReSamp B f` preserves `codLay` definitionally, so `nativeAnsAG` is unchanged. -/
theorem nativeAnsAG_reSamp_eq {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (f : SampFn I) (capG : I.Tag → ℕ) :
    nativeAnsAG (ansBridgeReSamp B f) capG = nativeAnsAG B capG := rfl

/-! ## 2. Machine-checked `WidenRoom` witnesses (Regimes A & B) -/

/-- Regime A (`w = 64`), `N = 2 ^ 18` (`262,144` bytes). -/
theorem widenRoom_64_2pow18 : WidenRoom 64 (2 ^ 18) := by
  refine ⟨?_, ?_⟩ <;> simp only [Fits, opFitsK] <;> norm_num

/-- Regime A (`w = 64`), `N = 2 ^ 50`. -/
theorem widenRoom_64_2pow50 : WidenRoom 64 (2 ^ 50) := by
  refine ⟨?_, ?_⟩ <;> simp only [Fits, opFitsK] <;> norm_num

/-- Regime A (`w = 64`), per-tag `Auth` answer cap `2 ^ 23 / 9 = 932,067` bytes (also covers
`2 ^ 17 / 9`, `2 ^ 18 / 9`, and `8 / 9` by `WidenRoom.mono`). -/
theorem widenRoom_64_authAnsCap_2pow23 : WidenRoom 64 (2 ^ 23 / 9) := by
  refine ⟨?_, ?_⟩ <;> simp only [Fits, opFitsK] <;> norm_num

/-- Regime A (`w = 64`), `2 ^ 17 / 9 = 14,563` bytes (fixed / challenger `Auth` tags). -/
theorem widenRoom_64_2pow17_div9 : WidenRoom 64 (2 ^ 17 / 9) :=
  widenRoom_64_authAnsCap_2pow23.mono (by decide)

/-- Regime B (`w = 192`), `2 ^ 23 / 9 = 932,067` bytes. -/
theorem widenRoom_192_authAnsCap_2pow23 : WidenRoom 192 (2 ^ 23 / 9) := by
  refine ⟨?_, ?_⟩ <;> simp only [Fits, opFitsK] <;> norm_num

/-! ## 3. `exprFitsW` of `canonSaltE` (for `pqPrfMkIface`) -/

private theorem zero32_len : (List.replicate 32 (0 : UInt8)).length = 32 :=
  List.length_replicate

/-- **`exprFitsW` of `canonSaltE s M e`** (`32 ≤ M.val`) under `WidenRoom w (N + 64)` and the
salt byte-length bound `∀ bs ∈ e.eval ρ, bs.length ≤ N`. -/
theorem exprFitsW_canonSaltE {w N : ℕ} (hN : WidenRoom w (N + 64)) {s M : ℕ+}
    (hM : 32 ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) (ρ : Env Γ)
    (he : exprFitsW w sEnc e ρ) (hl : ∀ bs ∈ e.eval ρ, bs.length ≤ N) :
    exprFitsW w sEnc (canonSaltE s M e) ρ := by
  have hM' : (32 : ℕ+).val ≤ M.val := hM
  have h32 : WidenRoom w 32 := hN.mono (by omega)
  have hzero : ∀ {Δ : List (Ty pqAtomicSig)} (ρ' : Env Δ),
      exprFitsW w sEnc (zero32E (Γ := Δ)) ρ' := by
    intro Δ ρ'
    refine ⟨trivial, ?_, ?_⟩
    · change Fits w (sEnc (S := pqAtomicSig) (AtomicSort.pbytes 32) (List.replicate 32 0)).length
      rw [sEnc_pbytes_length, zero32_len]
      exact lt_of_le_of_lt (by omega) h32.2
    · refine lt_of_le_of_lt ?_ h32.1
      apply Nat.mul_le_mul_left
      change 1 + ((List.replicate 32 (0 : UInt8)).length + 31) / 32 + 1 + 1 ≤
        2 * ((32 + 31) / 32 + 1) + 1
      rw [zero32_len]; decide
  refine ⟨he, ?_⟩
  rcases hopt : e.eval ρ with _ | bs
  · exact exprFitsW_widenPBE h32 hM' zero32E ρ (hzero ρ) (by
      change (List.replicate 32 (0 : UInt8)).length ≤ 32; rw [zero32_len])
  · have hbs : bs.length ≤ N := hl bs (by rw [hopt]; rfl)
    refine exprFitsW_widenPBE h32 hM' (fit32VarE s) (.cons bs ρ) ?_ ?_
    · have hcat : exprFitsW w sEnc
          (.op (O := pqAtomicOps) (AtomicPureOp.pbytesCat s 32)
            (.pair (.var .zero) (zero32E (Γ := PBT s :: Γ))))
          (.cons bs ρ) := by
        refine ⟨⟨trivial, hzero (.cons bs ρ)⟩, ?_, ?_⟩
        · change Fits w (sEnc (S := pqAtomicSig) (AtomicSort.pbytes (s + 32))
            (bs ++ List.replicate 32 0)).length
          rw [sEnc_pbytes_length, List.length_append, zero32_len]
          exact lt_of_le_of_lt (by omega) hN.2
        · refine lt_of_le_of_lt ?_ hN.1
          apply Nat.mul_le_mul_left
          change (1 + ((bs.length + 31) / 32 + 1) +
            ((List.replicate 32 (0 : UInt8)).length + 31) / 32 + 1) +
            ((bs ++ List.replicate 32 (0 : UInt8)).length + 31) / 32 + 1 + 1 ≤
            2 * ((N + 64 + 31) / 32 + 1) + 1
          rw [List.length_append, zero32_len]
          have hd1 : (bs.length + 31) / 32 ≤ (N + 31) / 32 := Nat.div_le_div_right (by omega)
          have hd2 : (bs.length + 32 + 31) / 32 ≤ (N + 31) / 32 + 1 := by
            have : bs.length + 32 + 31 = (bs.length + 31) + 32 := by omega
            rw [this, Nat.add_div_right _ (by omega)]; omega
          have hd3 : (N + 64 + 31) / 32 = (N + 31) / 32 + 2 := by
            have : N + 64 + 31 = (N + 31) + 2 * 32 := by omega
            rw [this, Nat.add_mul_div_right _ _ (by omega)]
          omega
      refine ⟨hcat, ?_, ?_⟩
      · change Fits w (sEnc (S := pqAtomicSig) (AtomicSort.pbytes 32)
          ((bs ++ List.replicate 32 0).take 32)).length
        rw [sEnc_pbytes_length]
        have ht : ((bs ++ List.replicate 32 (0 : UInt8)).take 32).length ≤ 32 :=
          List.length_take_le _ _
        exact lt_of_le_of_lt (by omega) h32.2
      · refine lt_of_le_of_lt ?_ hN.1
        apply Nat.mul_le_mul_left
        change ((bs ++ List.replicate 32 (0 : UInt8)).length + 31) / 32 + 1 +
          (((bs ++ List.replicate 32 (0 : UInt8)).take 32).length + 31) / 32 + 1 + 1 ≤
          2 * ((N + 64 + 31) / 32 + 1) + 1
        have ht : ((bs ++ List.replicate 32 (0 : UInt8)).take 32).length ≤ 32 :=
          List.length_take_le _ _
        have htd : (((bs ++ List.replicate 32 (0 : UInt8)).take 32).length + 31) / 32 ≤ 1 := by
          have : ((bs ++ List.replicate 32 (0 : UInt8)).take 32).length + 31 ≤ 63 := by omega
          exact (Nat.div_le_div_right this).trans (by decide)
        rw [List.length_append, zero32_len]
        have hd2 : (bs.length + 32 + 31) / 32 ≤ (N + 64 + 31) / 32 :=
          Nat.div_le_div_right (by omega)
        omega
    · change ((bs ++ List.replicate 32 (0 : UInt8)).take 32).length ≤ 32
      exact List.length_take_le _ _

/-! ## 4. Layout-length invariance & byte bounds for `FirstMsgPTag` answers -/

private theorem sEnc_pbytes_eq_len (p q : ℕ+) (bs : List UInt8) :
    (sEnc (S := pqAtomicSig) (AtomicSort.pbytes p) bs).length =
      (sEnc (S := pqAtomicSig) (AtomicSort.pbytes q) bs).length := by
  rw [sEnc_pbytes_length, sEnc_pbytes_length]

private theorem layEnc_spqrInitSend_len (p c p' c' : ℕ+)
    (y : Option (List UInt8 × (Option (List UInt8) × List UInt8))) :
    (layEnc sEnc (fmTagLay (.spqrInitSend p c)) y).length =
      (layEnc sEnc (fmTagLay (.spqrInitSend p' c')) y).length := by
  dsimp only [fmTagLay]
  rcases y with _ | ⟨a, k?, b⟩
  · rw [layEnc_opt_none, layEnc_opt_none]
  · rw [layEnc_opt_some, layEnc_opt_some]
    simp only [pbLay, layEnc, List.length_cons, List.length_append, sEnc_pbytes_length]

private theorem layEnc_spqrInitRecv_len (p c p' c' : ℕ+)
    (y : Option (List UInt8 × Option (List UInt8))) :
    (layEnc sEnc (fmTagLay (.spqrInitRecv p c)) y).length =
      (layEnc sEnc (fmTagLay (.spqrInitRecv p' c')) y).length := by
  dsimp only [fmTagLay]
  rcases y with _ | ⟨a, k?⟩
  · rw [layEnc_opt_none, layEnc_opt_none]
  · rw [layEnc_opt_some, layEnc_opt_some]
    simp only [pbLay, layEnc, List.length_cons, List.length_append, sEnc_pbytes_length]

private theorem layEnc_aeadEnc_len (a m c a' m' c' : ℕ+) (y : List UInt8) :
    (layEnc sEnc (fmTagLay (.aeadEnc a m c)) y).length =
      (layEnc sEnc (fmTagLay (.aeadEnc a' m' c')) y).length := by
  simp only [fmTagLay, pbLay, layEnc, sEnc_pbytes_length]

private theorem layEnc_aeadDec_len (a c m a' c' m' : ℕ+) (y : Option (List UInt8)) :
    (layEnc sEnc (fmTagLay (.aeadDec a c m)) y).length =
      (layEnc sEnc (fmTagLay (.aeadDec a' c' m')) y).length := by
  dsimp only [fmTagLay]
  rcases y with _ | bs
  · rw [layEnc_opt_none, layEnc_opt_none]
  · rw [layEnc_opt_some, layEnc_opt_some]
    simp only [pbLay, layEnc, List.length_cons, sEnc_pbytes_length]

private theorem spqrInitSend_parts_le {p c : ℕ+} {cap : ℕ} {a b : List UInt8}
    {k? : Option (List UInt8)}
    (h : (layEnc sEnc (fmTagLay (.spqrInitSend p c)) (some (a, (k?, b)))).length ≤ cap) :
    a.length ≤ cap / 9 ∧ b.length ≤ cap / 9 := by
  dsimp only [fmTagLay] at h
  rw [layEnc_opt_some] at h
  simp only [pbLay, layEnc, List.length_cons, List.length_append, sEnc_pbytes_length] at h
  omega

private theorem spqrInitRecv_part_le {p c : ℕ+} {cap : ℕ} {a : List UInt8}
    {k? : Option (List UInt8)}
    (h : (layEnc sEnc (fmTagLay (.spqrInitRecv p c)) (some (a, k?))).length ≤ cap) :
    a.length ≤ cap / 9 := by
  dsimp only [fmTagLay] at h
  rw [layEnc_opt_some] at h
  simp only [pbLay, layEnc, List.length_cons, List.length_append, sEnc_pbytes_length] at h
  omega

private theorem aeadEnc_len_le {a m c : ℕ+} {cap : ℕ} {y : List UInt8}
    (h : (layEnc sEnc (fmTagLay (.aeadEnc a m c)) y).length ≤ cap) : y.length ≤ cap / 9 := by
  simp only [fmTagLay, pbLay, layEnc, sEnc_pbytes_length] at h
  omega

private theorem aeadDec_len_le {a c m : ℕ+} {cap : ℕ} {bs : List UInt8}
    (h : (layEnc sEnc (fmTagLay (.aeadDec a c m)) (some bs)).length ≤ cap) :
    bs.length ≤ cap / 9 := by
  dsimp only [fmTagLay] at h
  rw [layEnc_opt_some] at h
  simp only [pbLay, layEnc, List.length_cons, sEnc_pbytes_length] at h
  omega

/-! ## 5. Generic `AuthPTag` leaf lemmas (all 19 tags across any embedding `inj`) -/

section AuthPTagLeaf

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W₀ : OracleSpec ιW}
  [BitCodec W₀.Domain] [BitCodec (Σ q : W₀.Domain, W₀.Range q)]
  (B : PqIfaceAnsBridge I W₀) (W : CanonWidths) (capG : I.Tag → ℕ)
  (inj : AuthPTag → I.Tag)

/-- Helper: concrete `canonAuthPTagQuery` gsupp transfer when the codomain layouts match
`authPTagLay` and `capG` does not increase under `canonAuthPTag W`. -/
theorem canonAuthPTagQuery_gsupp_raw
    (qF : ∀ {Γ : List (Ty pqAtomicSig)} (t : AuthPTag),
      Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hqF_gsupp : ∀ {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom)
      (ρ : Env Γ) (y : t.cod.denote),
      y ∈ gsupp I (nativeAnsAG B capG) (wireEval (qF t e) ρ) →
        (layEnc sEnc (authPTagLay t) y).length ≤ capG (inj t))
    (hqF_mem : ∀ {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom)
      (ρ : Env Γ) (y : t.cod.denote),
      (layEnc sEnc (authPTagLay t) y).length ≤ capG (inj t) →
        y ∈ gsupp I (nativeAnsAG B capG) (wireEval (qF t e) ρ))
    (hCap : ∀ t : AuthPTag, capG (inj (canonAuthPTag W t)) ≤ capG (inj t))
    {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ) :
    gsupp I (nativeAnsAG B capG) (wireEval (canonAuthPTagQuery W qF t e) ρ) ⊆
      gsupp I (nativeAnsAG B capG) (wireEval (qF t e) ρ) := by
  intro y hy
  rcases t with pt | ft
  · cases pt with
    | sigSign m =>
      exact hqF_mem (.inl (.sigSign m)) e ρ y
        (le_trans (hqF_gsupp (.inl (.sigSign W.sig)) _ ρ y hy) (hCap (.inl (.sigSign m))))
    | sigVerify m =>
      exact hqF_mem (.inl (.sigVerify m)) e ρ y
        (le_trans (hqF_gsupp (.inl (.sigVerify W.sig)) _ ρ y hy) (hCap (.inl (.sigVerify m))))
    | hkdfDerive96 m =>
      exact hqF_mem (.inl (.hkdfDerive96 m)) e ρ y
        (le_trans (hqF_gsupp (.inl (.hkdfDerive96 W.hkdf)) _ ρ y hy)
          (hCap (.inl (.hkdfDerive96 m))))
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
      exact hy
  · cases ft with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hy
    | deriveMsgKeys s =>
      exact hqF_mem (.inr (.deriveMsgKeys s)) e ρ y
        (le_trans (hqF_gsupp (.inr (.deriveMsgKeys W.dmk)) _ ρ y hy)
          (hCap (.inr (.deriveMsgKeys s))))
    | spqrInitSend p c =>
      dsimp only [canonAuthPTagQuery] at hy
      split_ifs at hy with h
      · obtain ⟨rfl, rfl⟩ := h; exact hy
      · simp only [wireEval] at hy
        obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
        have hlen := hqF_gsupp (.inr (.spqrInitSend W.spqrP W.spqrC)) e ρ x hx
        have hval := mem_gsupp_pure hxy
        dsimp only [Expr.eval, Env.get] at hval
        rcases x with _ | ⟨a, k?, b⟩
        · cases hval
          exact hqF_mem (.inr (.spqrInitSend p c)) e ρ none
            (by
              change (layEnc sEnc (fmTagLay (.spqrInitSend p c)) none).length ≤ _
              rw [layEnc_spqrInitSend_len p c W.spqrP W.spqrC]
              exact le_trans hlen (hCap (.inr (.spqrInitSend p c))))
        · simp only [widenPBE_eval ht.1, widenPBE_eval ht.2, Expr.eval, Env.get] at hval
          cases hval
          refine hqF_mem (.inr (.spqrInitSend p c)) e ρ (some (a, k?, b)) ?_
          change (layEnc sEnc (fmTagLay (.spqrInitSend p c)) (some (a, k?, b))).length ≤ _
          rw [layEnc_spqrInitSend_len p c W.spqrP W.spqrC]
          exact le_trans hlen (hCap (.inr (.spqrInitSend p c)))
    | spqrInitRecv p c =>
      dsimp only [canonAuthPTagQuery] at hy
      split_ifs at hy with h
      · cases h
        refine hqF_mem (.inr (.spqrInitRecv W.spqrP c)) e ρ y ?_
        change (layEnc sEnc (fmTagLay (.spqrInitRecv W.spqrP c)) y).length ≤ _
        rw [layEnc_spqrInitRecv_len W.spqrP c W.spqrP W.spqrRecvC]
        exact le_trans (hqF_gsupp (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) _ ρ y hy)
          (hCap (.inr (.spqrInitRecv W.spqrP c)))
      · simp only [wireEval] at hy
        obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
        have hlen := hqF_gsupp (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) _ ρ x hx
        have hval := mem_gsupp_pure hxy
        dsimp only [Expr.eval, Env.get] at hval
        rcases x with _ | ⟨a, k?⟩
        · cases hval
          exact hqF_mem (.inr (.spqrInitRecv p c)) e ρ none
            (by
              change (layEnc sEnc (fmTagLay (.spqrInitRecv p c)) none).length ≤ _
              rw [layEnc_spqrInitRecv_len p c W.spqrP W.spqrRecvC]
              exact le_trans hlen (hCap (.inr (.spqrInitRecv p c))))
        · simp only [widenPBE_eval ht.1, Expr.eval, Env.get] at hval
          cases hval
          refine hqF_mem (.inr (.spqrInitRecv p c)) e ρ (some (a, k?)) ?_
          change (layEnc sEnc (fmTagLay (.spqrInitRecv p c)) (some (a, k?))).length ≤ _
          rw [layEnc_spqrInitRecv_len p c W.spqrP W.spqrRecvC]
          exact le_trans hlen (hCap (.inr (.spqrInitRecv p c)))
    | aeadEnc a m c =>
      dsimp only [canonAuthPTagQuery] at hy
      split_ifs at hy with h
      · cases h
        refine hqF_mem (.inr (.aeadEnc a m W.encC)) e ρ y ?_
        change (layEnc sEnc (fmTagLay (.aeadEnc a m W.encC)) y).length ≤ _
        rw [layEnc_aeadEnc_len a m W.encC W.encA W.encM W.encC]
        exact le_trans (hqF_gsupp (.inr (.aeadEnc W.encA W.encM W.encC)) _ ρ y hy)
          (hCap (.inr (.aeadEnc a m W.encC)))
      · simp only [wireEval] at hy
        obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
        have hlen := hqF_gsupp (.inr (.aeadEnc W.encA W.encM W.encC)) _ ρ x hx
        have hval := mem_gsupp_pure hxy
        simp only [Expr.eval, Env.get, widenPBE_eval ht.2.2] at hval
        cases hval
        refine hqF_mem (.inr (.aeadEnc a m c)) e ρ y ?_
        change (layEnc sEnc (fmTagLay (.aeadEnc a m c)) y).length ≤ _
        rw [layEnc_aeadEnc_len a m c W.encA W.encM W.encC]
        exact le_trans hlen (hCap (.inr (.aeadEnc a m c)))
    | aeadDec a c m =>
      dsimp only [canonAuthPTagQuery] at hy
      split_ifs at hy with h
      · cases h
        refine hqF_mem (.inr (.aeadDec a c W.decM)) e ρ y ?_
        change (layEnc sEnc (fmTagLay (.aeadDec a c W.decM)) y).length ≤ _
        rw [layEnc_aeadDec_len a c W.decM W.decA W.decC W.decM]
        exact le_trans (hqF_gsupp (.inr (.aeadDec W.decA W.decC W.decM)) _ ρ y hy)
          (hCap (.inr (.aeadDec a c W.decM)))
      · simp only [wireEval] at hy
        obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
        have hlen := hqF_gsupp (.inr (.aeadDec W.decA W.decC W.decM)) _ ρ x hx
        have hval := mem_gsupp_pure hxy
        dsimp only [Expr.eval, Env.get] at hval
        rcases x with _ | bs
        · cases hval
          exact hqF_mem (.inr (.aeadDec a c m)) e ρ none
            (by
              change (layEnc sEnc (fmTagLay (.aeadDec a c m)) none).length ≤ _
              rw [layEnc_aeadDec_len a c m W.decA W.decC W.decM]
              exact le_trans hlen (hCap (.inr (.aeadDec a c m))))
        · simp only [widenPBE_eval ht.2.2, Expr.eval, Env.get] at hval
          cases hval
          refine hqF_mem (.inr (.aeadDec a c m)) e ρ (some bs) ?_
          change (layEnc sEnc (fmTagLay (.aeadDec a c m)) (some bs)).length ≤ _
          rw [layEnc_aeadDec_len a c m W.decA W.decC W.decM]
          exact le_trans hlen (hCap (.inr (.aeadDec a c m)))

/-- Shared `compFitsW` leaf across all 19 `AuthPTag`s (for `pqAuthPrimIface`, `pqAuthSigAndDdhIface`,
`pqPrfMkIface`, and `pqPrfHmacIface`). -/
theorem canonAuthPTagQuery_fitsW_raw {w N : ℕ} (hN : WidenRoom w N)
    (qF : ∀ {Γ : List (Ty pqAtomicSig)} (t : AuthPTag),
      Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hqF_intro : ∀ {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom)
      (ρ : Env Γ),
      exprFitsW w sEnc e ρ →
      (∀ y : t.cod.denote, (layEnc sEnc (authPTagLay t) y).length ≤ capG (inj t) →
        ValFitsW w sEnc t.cod y) →
      compFitsW w sEnc (nativeAnsAG B capG) (qF t e) ρ)
    (hqF_elim : ∀ {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom)
      (ρ : Env Γ),
      compFitsW w sEnc (nativeAnsAG B capG) (qF t e) ρ →
      exprFitsW w sEnc e ρ ∧
        ∀ y : t.cod.denote, (layEnc sEnc (authPTagLay t) y).length ≤ capG (inj t) →
          ValFitsW w sEnc t.cod y)
    (hqF_gsupp : ∀ {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom)
      (ρ : Env Γ) (y : t.cod.denote),
      y ∈ gsupp I (nativeAnsAG B capG) (wireEval (qF t e) ρ) →
        (layEnc sEnc (authPTagLay t) y).length ≤ capG (inj t))
    (hCap : ∀ t : AuthPTag, capG (inj (canonAuthPTag W t)) ≤ capG (inj t))
    (hCapRoom : ∀ t : AuthPTag, WidenRoom w (capG (inj (canonAuthPTag W t)) / 9))
    {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ)
    (hq : AuthPTagArgLen N t (e.eval ρ))
    (hf : compFitsW w sEnc (nativeAnsAG B capG) (qF t e) ρ) :
    compFitsW w sEnc (nativeAnsAG B capG) (canonAuthPTagQuery W qF t e) ρ := by
  rcases t with pt | ft
  · cases pt with
    | sigSign m =>
      obtain ⟨he, hy⟩ := hqF_elim _ e ρ hf
      exact hqF_intro (.inl (.sigSign W.sig)) _ ρ (exprFitsW_widenSigDom hN ht e ρ he hq)
        fun y hly => hy y (le_trans hly (hCap (.inl (.sigSign m))))
    | sigVerify m =>
      obtain ⟨he, hy⟩ := hqF_elim _ e ρ hf
      exact hqF_intro (.inl (.sigVerify W.sig)) _ ρ (exprFitsW_widenSigDom hN ht e ρ he hq)
        fun y hly => hy y (le_trans hly (hCap (.inl (.sigVerify m))))
    | hkdfDerive96 m =>
      obtain ⟨he, hy⟩ := hqF_elim _ e ρ hf
      exact hqF_intro (.inl (.hkdfDerive96 W.hkdf)) _ ρ (exprFitsW_widenPBE hN ht e ρ he hq)
        fun y hly => hy y (le_trans hly (hCap (.inl (.hkdfDerive96 m))))
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
      exact hf
  · cases ft with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hf
    | deriveMsgKeys s =>
      obtain ⟨he, hy⟩ := hqF_elim _ e ρ hf
      exact hqF_intro (.inr (.deriveMsgKeys W.dmk)) _ ρ (exprFitsW_widenDmkDom hN ht e ρ he hq)
        fun y hly => hy y (le_trans hly (hCap (.inr (.deriveMsgKeys s))))
    | spqrInitSend p c =>
      dsimp only [canonAuthPTagQuery]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact hf
      · obtain ⟨he, hy⟩ := hqF_elim _ e ρ hf
        have hRoom : WidenRoom w (capG (inj (.inr (.spqrInitSend W.spqrP W.spqrC))) / 9) :=
          hCapRoom (.inr (.spqrInitSend p c))
        have hVal : ∀ y : (AuthPTag.cod (.inr (.spqrInitSend W.spqrP W.spqrC))).denote,
            (layEnc sEnc (fmTagLay (.spqrInitSend W.spqrP W.spqrC)) y).length ≤
              capG (inj (.inr (.spqrInitSend W.spqrP W.spqrC))) →
            ValFitsW w sEnc (AuthPTag.cod (.inr (.spqrInitSend W.spqrP W.spqrC))) y := by
          intro y hly
          have hly' : (layEnc sEnc (fmTagLay (.spqrInitSend p c)) y).length ≤
              capG (inj (.inr (.spqrInitSend p c))) := by
            rw [layEnc_spqrInitSend_len p c W.spqrP W.spqrC]
            exact le_trans hly (hCap (.inr (.spqrInitSend p c)))
          have hvy := hy y hly'
          rcases y with _ | ⟨a, k?, b⟩
          · trivial
          · exact ⟨by show Fits w _; rw [sEnc_pbytes_eq_len W.spqrP p a]; exact hvy.1,
              hvy.2.1,
              by show Fits w _; rw [sEnc_pbytes_eq_len W.spqrC c b]; exact hvy.2.2⟩
        refine ⟨hqF_intro (.inr (.spqrInitSend W.spqrP W.spqrC)) e ρ he hVal, fun y hgy => ?_⟩
        have hly := hqF_gsupp (.inr (.spqrInitSend W.spqrP W.spqrC)) e ρ y hgy
        refine ⟨hVal y hly, trivial, ?_⟩
        rcases y with _ | ⟨a, k?, b⟩
        · trivial
        · have ⟨ha, hb⟩ := spqrInitSend_parts_le hly
          exact ⟨exprFitsW_widenPBE hRoom ht.1 _ _ trivial ha, trivial,
            exprFitsW_widenPBE hRoom ht.2 _ _ trivial hb⟩
    | spqrInitRecv p c =>
      dsimp only [canonAuthPTagQuery]
      obtain ⟨he, hy⟩ := hqF_elim _ e ρ hf
      have hVal : ∀ y : (AuthPTag.cod (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))).denote,
          (layEnc sEnc (fmTagLay (.spqrInitRecv W.spqrP W.spqrRecvC)) y).length ≤
            capG (inj (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) →
          ValFitsW w sEnc (AuthPTag.cod (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) y := by
        intro y hly
        have hly' : (layEnc sEnc (fmTagLay (.spqrInitRecv p c)) y).length ≤
            capG (inj (.inr (.spqrInitRecv p c))) := by
          rw [layEnc_spqrInitRecv_len p c W.spqrP W.spqrRecvC]
          exact le_trans hly (hCap (.inr (.spqrInitRecv p c)))
        have hvy := hy y hly'
        rcases y with _ | ⟨a, k?⟩
        · trivial
        · exact ⟨by show Fits w _; rw [sEnc_pbytes_eq_len W.spqrP p a]; exact hvy.1, hvy.2⟩
      split_ifs with h
      · cases h
        exact hqF_intro (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) _ ρ
          (exprFitsW_widenSpqrRecvDom hN ht.2 e ρ he hq) hVal
      · have hRoom : WidenRoom w (capG (inj (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) / 9) :=
          hCapRoom (.inr (.spqrInitRecv p c))
        refine ⟨hqF_intro (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) _ ρ
          (exprFitsW_widenSpqrRecvDom hN ht.2 e ρ he hq) hVal, fun y hgy => ?_⟩
        have hly := hqF_gsupp (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) _ ρ y hgy
        refine ⟨hVal y hly, trivial, ?_⟩
        rcases y with _ | ⟨a, k?⟩
        · trivial
        · exact ⟨exprFitsW_widenPBE hRoom ht.1 _ _ trivial
            (spqrInitRecv_part_le (c := W.spqrRecvC) hly), trivial⟩
    | aeadEnc a m c =>
      dsimp only [canonAuthPTagQuery]
      obtain ⟨he, hy⟩ := hqF_elim _ e ρ hf
      have hVal : ∀ y : (AuthPTag.cod (.inr (.aeadEnc W.encA W.encM W.encC))).denote,
          (layEnc sEnc (fmTagLay (.aeadEnc W.encA W.encM W.encC)) y).length ≤
            capG (inj (.inr (.aeadEnc W.encA W.encM W.encC))) →
          ValFitsW w sEnc (AuthPTag.cod (.inr (.aeadEnc W.encA W.encM W.encC))) y := by
        intro y hly
        have hly' : (layEnc sEnc (fmTagLay (.aeadEnc a m c)) y).length ≤
            capG (inj (.inr (.aeadEnc a m c))) := by
          rw [layEnc_aeadEnc_len a m c W.encA W.encM W.encC]
          exact le_trans hly (hCap (.inr (.aeadEnc a m c)))
        have hvy := hy y hly'
        show Fits w _
        rw [sEnc_pbytes_eq_len W.encC c y]
        exact hvy
      split_ifs with h
      · cases h
        exact hqF_intro (.inr (.aeadEnc W.encA W.encM W.encC)) _ ρ
          (exprFitsW_widenAeadDom hN ht.1 ht.2.1 e ρ he hq.1 hq.2) hVal
      · have hRoom : WidenRoom w (capG (inj (.inr (.aeadEnc W.encA W.encM W.encC))) / 9) :=
          hCapRoom (.inr (.aeadEnc a m c))
        refine ⟨hqF_intro (.inr (.aeadEnc W.encA W.encM W.encC)) _ ρ
          (exprFitsW_widenAeadDom hN ht.1 ht.2.1 e ρ he hq.1 hq.2) hVal, fun y hgy => ?_⟩
        have hly := hqF_gsupp (.inr (.aeadEnc W.encA W.encM W.encC)) _ ρ y hgy
        exact ⟨hVal y hly, exprFitsW_widenPBE hRoom ht.2.2 _ _ trivial
          (aeadEnc_len_le (a := W.encA) (m := W.encM) hly)⟩
    | aeadDec a c m =>
      dsimp only [canonAuthPTagQuery]
      obtain ⟨he, hy⟩ := hqF_elim _ e ρ hf
      have hVal : ∀ y : (AuthPTag.cod (.inr (.aeadDec W.decA W.decC W.decM))).denote,
          (layEnc sEnc (fmTagLay (.aeadDec W.decA W.decC W.decM)) y).length ≤
            capG (inj (.inr (.aeadDec W.decA W.decC W.decM))) →
          ValFitsW w sEnc (AuthPTag.cod (.inr (.aeadDec W.decA W.decC W.decM))) y := by
        intro y hly
        have hly' : (layEnc sEnc (fmTagLay (.aeadDec a c m)) y).length ≤
            capG (inj (.inr (.aeadDec a c m))) := by
          rw [layEnc_aeadDec_len a c m W.decA W.decC W.decM]
          exact le_trans hly (hCap (.inr (.aeadDec a c m)))
        have hvy := hy y hly'
        rcases y with _ | bs
        · trivial
        · show Fits w _
          rw [sEnc_pbytes_eq_len W.decM m bs]
          exact hvy
      split_ifs with h
      · cases h
        exact hqF_intro (.inr (.aeadDec W.decA W.decC W.decM)) _ ρ
          (exprFitsW_widenAeadDom hN ht.1 ht.2.1 e ρ he hq.1 hq.2) hVal
      · have hRoom : WidenRoom w (capG (inj (.inr (.aeadDec W.decA W.decC W.decM))) / 9) :=
          hCapRoom (.inr (.aeadDec a c m))
        refine ⟨hqF_intro (.inr (.aeadDec W.decA W.decC W.decM)) _ ρ
          (exprFitsW_widenAeadDom hN ht.1 ht.2.1 e ρ he hq.1 hq.2) hVal, fun y hgy => ?_⟩
        have hly := hqF_gsupp (.inr (.aeadDec W.decA W.decC W.decM)) _ ρ y hgy
        refine ⟨hVal y hly, trivial, ?_⟩
        rcases y with _ | bs
        · trivial
        · exact exprFitsW_widenPBE hRoom ht.2.2 _ _ trivial
            (aeadDec_len_le (a := W.decA) (c := W.decC) hly)

end AuthPTagLeaf

/-! ## 6. The four `Auth` interfaces: `gsupp` & `compFitsW` along canonicalizer + `reSampC` -/

/-! ### 6a. `pqAuthPrimIface` (`ck`, `shcr`, `cpa`) -/

theorem gsupp_canonAuthPrimReSamp_subset (f : SampFn pqAuthPrimIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthPrimIface.smp.samp s x))
    (W : CanonWidths) (capG : pqAuthPrimIface.Tag → ℕ)
    (hCap : ∀ t, capG (canonAuthPTag W t) ≤ capG t)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hR : QueriesIn (AuthPTagInRange W) c)
    (ρ : Env Γ) :
    gsupp (reSampI pqAuthPrimIface f) (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge f) capG)
        (wireEval (reSampC f (canonAuthPrimC W c)) ρ) ⊆
      gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c ρ) := by
  rw [nativeAnsAG_reSamp_eq]
  refine subset_trans (gsupp_reSampC_subset f hfs (nativeAnsAG pqAuthPrimAnsBridge capG) _ ρ) ?_
  refine CompSim.gsupp_subset
    (nativeAnsAG pqAuthPrimAnsBridge capG) (nativeAnsAG pqAuthPrimAnsBridge capG)
    (L := fun {Γ} {t} (c c' : Comp pqAtomicOps pqAuthPrimIface Γ t) =>
      ∀ ρ : Env Γ, gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c' ρ) ⊆
        gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c ρ))
    (fun _ _ hl => hl)
    (compSim_mapQueryComp_inL _ _
      (fun s e ρ' y hy => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset hy))
      (fun g hg e ρ' => canonAuthPTagQuery_gsupp_raw pqAuthPrimAnsBridge W capG id
        (fun t e' => Comp.query (I := pqAuthPrimIface) t e')
        (fun t e' ρ'' y hy => gsupp_query_inr_subset (nativeAnsAG pqAuthPrimAnsBridge capG) t _ hy)
        (fun t e' ρ'' y hy => mem_gsupp_query (nativeAnsAG pqAuthPrimAnsBridge capG) t _ y hy)
        hCap g hg e ρ') c hR) ρ

/-- **`compFitsW` for `reSampC f (canonAuthPrimC W c)`** (`pqAuthPrimIface`: `ck`, `shcr`, `cpa`)
under per-tag `nativeAnsAG pqAuthPrimAnsBridge capG`. -/
theorem compFitsW_canonAuthPrimReSamp (f : SampFn pqAuthPrimIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthPrimIface.smp.samp s x))
    (W : CanonWidths) (capG : pqAuthPrimIface.Tag → ℕ)
    (hCap : ∀ t, capG (canonAuthPTag W t) ≤ capG t)
    {w N : ℕ} (hN : WidenRoom w N)
    (hCapRoom : ∀ t, WidenRoom w (capG (canonAuthPTag W t) / 9))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hR : QueriesIn (AuthPTagInRange W) c)
    (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqAuthPrimAnsBridge capG) (AuthPTagArgLen N) c ρ)
    (hc : compFitsW w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG) c ρ) :
    compFitsW (I := reSampI pqAuthPrimIface f) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge f) capG)
      (reSampC f (canonAuthPrimC W c)) ρ := by
  rw [nativeAnsAG_reSamp_eq]
  refine compFitsW_reSampC f hfs w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG) _ ρ ?_
  exact CanonSigDdhLeafOK.CompSim.fitsW_args
    (L := fun {Γ} {t} (c c' : Comp pqAtomicOps pqAuthPrimIface Γ t) =>
      (∀ ρ : Env Γ, gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c' ρ) ⊆
        gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c ρ)) ∧
      (∀ ρ : Env Γ, compQFit (nativeAnsAG pqAuthPrimAnsBridge capG) (AuthPTagArgLen N) c ρ →
        compFitsW w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG) c ρ →
        compFitsW w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG) c' ρ))
    w sEnc _ _ (AuthPTagArgLen N) (fun _ _ hl => hl.1) (fun _ _ hl => hl.2)
    (compSim_mapQueryComp_inL _ _
      (fun s e => ⟨fun ρ' y hy => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset hy),
        fun _ _ hf => hf⟩)
      (fun g hg e =>
        ⟨fun ρ' => canonAuthPTagQuery_gsupp_raw pqAuthPrimAnsBridge W capG id
            (fun t e' => Comp.query (I := pqAuthPrimIface) t e')
            (fun t e' ρ'' y hy => gsupp_query_inr_subset (nativeAnsAG pqAuthPrimAnsBridge capG) t _ hy)
            (fun t e' ρ'' y hy => mem_gsupp_query (nativeAnsAG pqAuthPrimAnsBridge capG) t _ y hy)
            hCap g hg e ρ',
         fun ρ' hqg hf => canonAuthPTagQuery_fitsW_raw pqAuthPrimAnsBridge W capG id hN
            (fun t e' => Comp.query (I := pqAuthPrimIface) t e')
            (fun t e' ρ'' he' hy => ⟨he', hy⟩)
            (fun t e' ρ'' hf' => hf')
            (fun t e' ρ'' y hy => gsupp_query_inr_subset (nativeAnsAG pqAuthPrimAnsBridge capG) t _ hy)
            hCap hCapRoom g hg e ρ' hqg hf⟩)
      c hR) ρ hq hc

/-- Uniform-cap specialization (`pqAuthPrimAnsBridge.nativeAnsA cap`). -/
theorem compFitsW_canonAuthPrimReSamp_const (f : SampFn pqAuthPrimIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthPrimIface.smp.samp s x))
    (W : CanonWidths) (cap : ℕ) {w N : ℕ} (hN : WidenRoom w N)
    (hCapRoom : WidenRoom w (cap / 9))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hR : QueriesIn (AuthPTagInRange W) c)
    (ρ : Env Γ)
    (hq : compQFit (pqAuthPrimAnsBridge.nativeAnsA cap) (AuthPTagArgLen N) c ρ)
    (hc : compFitsW w sEnc (pqAuthPrimAnsBridge.nativeAnsA cap) c ρ) :
    compFitsW (I := reSampI pqAuthPrimIface f) w sEnc
      ((ansBridgeReSamp pqAuthPrimAnsBridge f).nativeAnsA cap)
      (reSampC f (canonAuthPrimC W c)) ρ :=
  compFitsW_canonAuthPrimReSamp f hfs W (fun _ => cap) (fun _ => le_rfl) hN (fun _ => hCapRoom)
    c hR ρ hq hc

/-! ### 6b. `pqAuthSigAndDdhIface` (`Auth.sig`, `Auth.gdh`) -/

private theorem canonAuthSigDdhQuery_gsupp_leaf (W : CanonWidths)
    (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) :
    gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
        (wireEval (canonAuthSigDdhQuery W g e) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
        (wireEval (.query g e) ρ) := by
  rcases g with t0 | (m | ⟨⟩)
  · exact canonAuthPTagQuery_gsupp_raw pqAuthSigDdhAnsBridge W capG Sum.inl
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
      (fun t' e' ρ'' y hy =>
        gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
          (nativeAnsAG pqAuthSigDdhAnsBridge capG) (Sum.inl t') (e'.eval ρ'') hy)
      (fun t' e' ρ'' y hy =>
        mem_gsupp_query (I := pqAuthSigAndDdhIface)
          (nativeAnsAG pqAuthSigDdhAnsBridge capG) (Sum.inl t') (e'.eval ρ'') y hy)
      (fun t' => hCap (Sum.inl t')) t0 hg e ρ
  · intro y hy
    exact mem_gsupp_query (I := pqAuthSigAndDdhIface)
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) (Sum.inr (Sum.inl m)) (e.eval ρ) y
      (le_trans (gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
        (nativeAnsAG pqAuthSigDdhAnsBridge capG) (Sum.inr (Sum.inl W.sig)) _ hy)
        (hCap (Sum.inr (Sum.inl m))))
  · intro y hy; exact hy

theorem gsupp_canonAuthSigDdhReSamp_subset (f : SampFn pqAuthSigAndDdhIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (W : CanonWidths) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hR : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) :
    gsupp (reSampI pqAuthSigAndDdhIface f)
        (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG)
        (wireEval (reSampC f (canonAuthSigDdhC W c)) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ) := by
  rw [nativeAnsAG_reSamp_eq]
  refine subset_trans (gsupp_reSampC_subset f hfs (nativeAnsAG pqAuthSigDdhAnsBridge capG) _ ρ) ?_
  refine CompSim.gsupp_subset
    (nativeAnsAG pqAuthSigDdhAnsBridge capG) (nativeAnsAG pqAuthSigDdhAnsBridge capG)
    (L := fun {Γ} {t} (c c' : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) =>
      ∀ ρ : Env Γ, gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
          (wireEval c' ρ) ⊆
        gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ))
    (fun _ _ hl => hl)
    (compSim_mapQueryComp_inL _ _
      (fun s e ρ' y hy => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset hy))
      (fun g hg e ρ' => canonAuthSigDdhQuery_gsupp_leaf W capG hCap g hg e ρ')
      c hR) ρ

/-- **`compFitsW` for `reSampC f (canonAuthSigDdhC W c)`** (`pqAuthSigAndDdhIface`: `Auth.sig`,
`Auth.gdh`) across **all 19 `AuthPTag`s** + signing oracle + DDH oracle under per-tag
`nativeAnsAG pqAuthSigDdhAnsBridge capG`. -/
theorem compFitsW_canonAuthSigDdhReSamp (f : SampFn pqAuthSigAndDdhIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (W : CanonWidths) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    {w N : ℕ} (hN : WidenRoom w N)
    (hCapRoom : ∀ t : AuthPTag, WidenRoom w (capG (.inl (canonAuthPTag W t)) / 9))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hR : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuthSigDdhArgLen N) c ρ)
    (hc : compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c ρ) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface f) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge f) capG)
      (reSampC f (canonAuthSigDdhC W c)) ρ := by
  rw [nativeAnsAG_reSamp_eq]
  refine compFitsW_reSampC f hfs w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) _ ρ ?_
  exact CanonSigDdhLeafOK.CompSim.fitsW_args
    (L := fun {Γ} {t} (c c' : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) =>
      (∀ ρ : Env Γ, gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG)
          (wireEval c' ρ) ⊆
        gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ)) ∧
      (∀ ρ : Env Γ, compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuthSigDdhArgLen N) c ρ →
        compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c ρ →
        compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c' ρ))
    w sEnc _ _ (AuthSigDdhArgLen N) (fun _ _ hl => hl.1) (fun _ _ hl => hl.2)
    (compSim_mapQueryComp_inL _ _
      (fun s e => ⟨fun ρ' y hy => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset hy),
        fun _ _ hf => hf⟩)
      (fun g hg e =>
        ⟨fun ρ' => canonAuthSigDdhQuery_gsupp_leaf W capG hCap g hg e ρ',
         fun ρ' hqg hf => by
          rcases g with t0 | (m | ⟨⟩)
          · exact canonAuthPTagQuery_fitsW_raw pqAuthSigDdhAnsBridge W capG Sum.inl hN
              (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
              (fun t' e' ρ'' he' hy => ⟨he', hy⟩)
              (fun t' e' ρ'' hf' => hf')
              (fun t' e' ρ'' y hy =>
                gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
                  (nativeAnsAG pqAuthSigDdhAnsBridge capG) (Sum.inl t') (e'.eval ρ'') hy)
              (fun t' => hCap (Sum.inl t')) hCapRoom t0 hg e ρ' hqg hf
          · exact ⟨exprFitsW_widenPBE hN hg e ρ' hf.1 hqg, fun y hy =>
              hf.2 y (le_trans hy (hCap (Sum.inr (Sum.inl m))))⟩
          · exact hf⟩)
      c hR) ρ hq hc

/-! ### 6c. `pqPrfMkIface` (`Auth.mk`) -/

private theorem canonPrfMkQuery_gsupp_leaf (W : CanonWidths) (capG : pqPrfMkIface.Tag → ℕ)
    (hCap : ∀ g, capG (canonPrfMkTag W g) ≤ capG g)
    {Γ : List (Ty pqAtomicSig)} (g : pqPrfMkIface.Tag)
    (hg : PrfMkTagInRange W g) (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g))
    (ρ : Env Γ) :
    gsupp pqPrfMkIface (nativeAnsAG pqPrfMkAnsBridge capG)
        (wireEval (canonPrfMkQuery W g e) ρ) ⊆
      gsupp pqPrfMkIface (nativeAnsAG pqPrfMkAnsBridge capG) (wireEval (.query g e) ρ) := by
  rcases g with t0 | s
  · exact canonAuthPTagQuery_gsupp_raw pqPrfMkAnsBridge W capG Sum.inl
      (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
      (fun t' e' ρ'' y hy =>
        gsupp_query_inr_subset (I := pqPrfMkIface)
          (nativeAnsAG pqPrfMkAnsBridge capG) (Sum.inl t') (e'.eval ρ'') hy)
      (fun t' e' ρ'' y hy =>
        mem_gsupp_query (I := pqPrfMkIface)
          (nativeAnsAG pqPrfMkAnsBridge capG) (Sum.inl t') (e'.eval ρ'') y hy)
      (fun t' => hCap (Sum.inl t')) t0 hg e ρ
  · intro y hy
    exact mem_gsupp_query (I := pqPrfMkIface)
      (nativeAnsAG pqPrfMkAnsBridge capG) (Sum.inr s) (e.eval ρ) y
      (le_trans (gsupp_query_inr_subset (I := pqPrfMkIface)
        (nativeAnsAG pqPrfMkAnsBridge capG) (Sum.inr W.prfMk) _ hy) (hCap (Sum.inr s)))

theorem gsupp_canonPrfMkReSamp_subset (f : SampFn pqPrfMkIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqPrfMkIface.smp.samp s x))
    (W : CanonWidths) (capG : pqPrfMkIface.Tag → ℕ)
    (hCap : ∀ g, capG (canonPrfMkTag W g) ≤ capG g)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hR : QueriesIn (PrfMkTagInRange W) c)
    (ρ : Env Γ) :
    gsupp (reSampI pqPrfMkIface f) (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge f) capG)
        (wireEval (reSampC f (canonPrfMkC W c)) ρ) ⊆
      gsupp pqPrfMkIface (nativeAnsAG pqPrfMkAnsBridge capG) (wireEval c ρ) := by
  rw [nativeAnsAG_reSamp_eq]
  refine subset_trans (gsupp_reSampC_subset f hfs (nativeAnsAG pqPrfMkAnsBridge capG) _ ρ) ?_
  refine CompSim.gsupp_subset
    (nativeAnsAG pqPrfMkAnsBridge capG) (nativeAnsAG pqPrfMkAnsBridge capG)
    (L := fun {Γ} {t} (c c' : Comp pqAtomicOps pqPrfMkIface Γ t) =>
      ∀ ρ : Env Γ, gsupp pqPrfMkIface (nativeAnsAG pqPrfMkAnsBridge capG) (wireEval c' ρ) ⊆
        gsupp pqPrfMkIface (nativeAnsAG pqPrfMkAnsBridge capG) (wireEval c ρ))
    (fun _ _ hl => hl)
    (compSim_mapQueryComp_inL _ _
      (fun s e ρ' y hy => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset hy))
      (fun g hg e ρ' => canonPrfMkQuery_gsupp_leaf W capG hCap g hg e ρ')
      c hR) ρ

/-- **`compFitsW` for `reSampC f (canonPrfMkC W c)`** (`pqPrfMkIface`: `Auth.mk`) under per-tag
`nativeAnsAG pqPrfMkAnsBridge capG`. Takes `hMk : 32 ≤ W.prfMk.val` and `WidenRoom w (N + 64)`
(covering the `pbytesCat s 32` / `pbytesTakeK` zero-padding inside `canonSaltE s W.prfMk e`). -/
theorem compFitsW_canonPrfMkReSamp (f : SampFn pqPrfMkIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqPrfMkIface.smp.samp s x))
    (W : CanonWidths) (hMk : 32 ≤ W.prfMk.val) (capG : pqPrfMkIface.Tag → ℕ)
    (hCap : ∀ g, capG (canonPrfMkTag W g) ≤ capG g)
    {w N : ℕ} (hN : WidenRoom w (N + 64))
    (hCapRoom : ∀ t : AuthPTag, WidenRoom w (capG (.inl (canonAuthPTag W t)) / 9))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hR : QueriesIn (PrfMkTagInRange W) c)
    (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqPrfMkAnsBridge capG) (AuthPrfMkArgLen N) c ρ)
    (hc : compFitsW w sEnc (nativeAnsAG pqPrfMkAnsBridge capG) c ρ) :
    compFitsW (I := reSampI pqPrfMkIface f) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge f) capG)
      (reSampC f (canonPrfMkC W c)) ρ := by
  have hN0 : WidenRoom w N := hN.mono (by omega)
  rw [nativeAnsAG_reSamp_eq]
  refine compFitsW_reSampC f hfs w sEnc (nativeAnsAG pqPrfMkAnsBridge capG) _ ρ ?_
  exact CanonSigDdhLeafOK.CompSim.fitsW_args
    (L := fun {Γ} {t} (c c' : Comp pqAtomicOps pqPrfMkIface Γ t) =>
      (∀ ρ : Env Γ, gsupp pqPrfMkIface (nativeAnsAG pqPrfMkAnsBridge capG) (wireEval c' ρ) ⊆
        gsupp pqPrfMkIface (nativeAnsAG pqPrfMkAnsBridge capG) (wireEval c ρ)) ∧
      (∀ ρ : Env Γ, compQFit (nativeAnsAG pqPrfMkAnsBridge capG) (AuthPrfMkArgLen N) c ρ →
        compFitsW w sEnc (nativeAnsAG pqPrfMkAnsBridge capG) c ρ →
        compFitsW w sEnc (nativeAnsAG pqPrfMkAnsBridge capG) c' ρ))
    w sEnc _ _ (AuthPrfMkArgLen N) (fun _ _ hl => hl.1) (fun _ _ hl => hl.2)
    (compSim_mapQueryComp_inL _ _
      (fun s e => ⟨fun ρ' y hy => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset hy),
        fun _ _ hf => hf⟩)
      (fun g hg e =>
        ⟨fun ρ' => canonPrfMkQuery_gsupp_leaf W capG hCap g hg e ρ',
         fun ρ' hqg hf => by
          rcases g with t0 | s
          · exact canonAuthPTagQuery_fitsW_raw pqPrfMkAnsBridge W capG Sum.inl hN0
              (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
              (fun t' e' ρ'' he' hy => ⟨he', hy⟩)
              (fun t' e' ρ'' hf' => hf')
              (fun t' e' ρ'' y hy =>
                gsupp_query_inr_subset (I := pqPrfMkIface)
                  (nativeAnsAG pqPrfMkAnsBridge capG) (Sum.inl t') (e'.eval ρ'') hy)
              (fun t' => hCap (Sum.inl t')) hCapRoom t0 hg e ρ' hqg hf
          · refine ⟨exprFitsW_canonSaltE hN hMk e ρ' hf.1 (fun bs hbs => ?_), fun y hy =>
              hf.2 y (le_trans hy (hCap (Sum.inr s)))⟩
            have hq' : AuthPrfMkArgLen N (.inr s) (e.eval ρ') := hqg
            have hmem : e.eval ρ' = some bs := Option.mem_def.mp hbs
            simpa [AuthPrfMkArgLen, hmem] using hq'⟩)
      c hR) ρ hq hc

/-! ### 6d. `pqPrfHmacIface` (`Auth.int`) -/

/-! ## 7. `AuthPTagArgLen` → `AuthDomShort` implications -/

/-- Explicit key/randomness `≤ 32`-byte guard on `spqrInitSend` and `spqrInitRecv` (not enforced
by `AuthPTagArgLen`). -/
@[expose] def AuthSpqrKeyGuard : (t : AuthPTag) → t.dom.denote → Prop
  | .inr (.spqrInitSend _ _), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (k, _) => k.length ≤ 32
  | _, _ => True

theorem authDomShort_of_argLen {B B_spqr B_pt B_ct : ℕ}
    (hS : B ≤ B_spqr) (hP : B ≤ B_pt) (hC : B ≤ B_ct)
    (t : AuthPTag) (x : t.dom.denote)
    (hLen : AuthPTagArgLen B t x) (hKey : AuthSpqrKeyGuard t x) :
    AuthDomShort B_spqr B_pt B_ct t x := by
  rcases t with t | t
  · trivial
  · cases t with
    | spqrInitSend _ _ => exact hKey
    | spqrInitRecv _ _ => exact ⟨hKey, le_trans hLen hS⟩
    | aeadEnc _ _ _ => exact le_trans hLen.2 hP
    | aeadDec _ _ _ => exact le_trans hLen.2 hC
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => trivial

theorem authSigDdhDomShort_of_argLen {B B_spqr B_pt B_ct : ℕ}
    (hS : B ≤ B_spqr) (hP : B ≤ B_pt) (hC : B ≤ B_ct)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (hLen : AuthSigDdhArgLen B g x)
    (hKey : match g with | .inl t => AuthSpqrKeyGuard t x | .inr _ => True) :
    AuthSigDdhDomShort B_spqr B_pt B_ct g x := by
  rcases g with t | _
  · exact authDomShort_of_argLen hS hP hC t x hLen hKey
  · trivial

/-! ## 8. Query-local static byte checkers `compQB_*` for the four `Auth` interfaces -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
