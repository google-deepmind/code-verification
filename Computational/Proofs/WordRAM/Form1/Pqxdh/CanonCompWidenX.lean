/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp  -- proof-setup: allow-public-import

/-!
# Kernel-reducible restatement of the `pqAuthPrimIface` canonicalizer (`CanonCompWidenX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

`CanonComp.pnatSub` is not `@[expose]`, so in importing modules the cast
`castPB (k_add_pnatSub hlt) …` emitted by `widenPBE k M` for `k < M` (e.g. `sigSign 33 → 1569`)
does not reduce, and `rfl` / `decide` certificates over `canonAuthPrimC W c` get stuck. This file
provides an exposed copy `widenPBEX` (via `pnatSubX`), a widener-parametric copy
`canonAuthPTagQueryG` of `canonAuthPTagQuery`, and the propositional rewrite

* `canonAuthPrimC_eq_X : canonAuthPrimC W c = mapQueryComp (canonAuthPTagQueryG wdX W query) c`,

after which certificates close by `rfl`. No `import all`, no edits to `CanonComp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX

open OracleSpec
open _root_.ReductionDsl (Ty Expr Comp Iface pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh.Costed (msgKeysT AuthPTag pqAuthPrimIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths PBT castPB pnatSub
  k_add_pnatSub widenPBE widenSigDom widenSpqrRecvDom widenDmkDom widenAeadDom
  canonAuthPTagQuery mapQueryComp canonAuthPrimC)

/-- Exposed copy of `CanonComp.pnatSub`. -/
@[expose] def pnatSubX (M k : ℕ+) (hlt : k.val < M.val) : ℕ+ :=
  ⟨M.val - k.val, Nat.sub_pos_of_lt hlt⟩

theorem k_add_pnatSubX {k M : ℕ+} (hlt : k.val < M.val) : k + pnatSubX M k hlt = M :=
  Subtype.ext (Nat.add_sub_of_le (Nat.le_of_lt hlt))

theorem pnatSub_eq_X {k M : ℕ+} (hlt : k.val < M.val) : pnatSub M k hlt = pnatSubX M k hlt :=
  add_left_cancel ((k_add_pnatSub hlt).trans (k_add_pnatSubX hlt).symm)

/-- Exposed copy of `CanonComp.widenPBE` (through `pnatSubX`). -/
@[expose] def widenPBEX (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) : Expr pqAtomicOps Γ (PBT M) :=
  if h : k = M then
    castPB h e
  else if hlt : k.val < M.val then
    castPB (k_add_pnatSubX hlt)
      (.op (O := pqAtomicOps) (.pbytesWiden k (pnatSubX M k hlt)) e)
  else
    .op (O := pqAtomicOps) (.pbytesTakeK k M) e

theorem castWiden_congr {Γ : List (Ty pqAtomicSig)} {k M d d' : ℕ+} (hd : d = d')
    (h : k + d = M) (h' : k + d' = M) (e : Expr pqAtomicOps Γ (PBT k)) :
    castPB h (.op (O := pqAtomicOps) (.pbytesWiden k d) e) =
      castPB h' (.op (O := pqAtomicOps) (.pbytesWiden k d') e) := by
  subst hd; rfl

theorem widenPBE_eq_X (k M : ℕ+) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)) :
    widenPBE k M e = widenPBEX k M e := by
  unfold widenPBE widenPBEX
  by_cases h : k = M
  · simp only [h, ↓reduceDIte]
  · by_cases hlt : k.val < M.val
    · simp only [h, hlt, ↓reduceDIte]
      exact castWiden_congr (pnatSub_eq_X hlt) _ _ e
    · simp only [h, hlt, ↓reduceDIte]

/-- Widener signature (explicit context). -/
abbrev WdT : Type :=
  (k M : ℕ+) → (Γ : List (Ty pqAtomicSig)) → Expr pqAtomicOps Γ (PBT k) → Expr pqAtomicOps Γ (PBT M)

@[expose] def wdStd : WdT := fun k M Γ e => widenPBE k M (Γ := Γ) e
@[expose] def wdX : WdT := fun k M Γ e => widenPBEX k M (Γ := Γ) e

theorem wdStd_eq_wdX : wdStd = wdX := by
  funext k M Γ e; exact widenPBE_eq_X k M e

@[expose] def widenSigDomG (wd : WdT) (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT M) (PBT 64))) :=
  if h : m = M then h ▸ e
  else .letE e (.pair (.fst (.var .zero))
    (.pair (wd m M _ (.fst (.snd (.var .zero)))) (.snd (.snd (.var .zero)))))

@[expose] def widenSpqrRecvDomG (wd : WdT) (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    Expr pqAtomicOps Γ (.prod (PBT 32) (PBT M)) :=
  if h : c = M then h ▸ e
  else .letE e (.pair (.fst (.var .zero)) (wd c M _ (.snd (.var .zero))))

@[expose] def widenDmkDomG (wd : WdT) (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT M))) :=
  if h : s = M then h ▸ e
  else .letE e (.pair (.fst (.var .zero))
    (.caseOpt (.snd (.var .zero)) .none (.some (wd s M _ (.var .zero)))))

@[expose] def widenAeadDomG (wd : WdT) (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) :
    Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT A) (PBT B))) :=
  if h : a = A ∧ b = B then h.1 ▸ h.2 ▸ e
  else .letE e (.pair (.fst (.var .zero))
    (.pair (wd a A _ (.fst (.snd (.var .zero)))) (wd b B _ (.snd (.snd (.var .zero))))))

/-- Widener-parametric copy of `CanonComp.canonAuthPTagQuery`. -/
@[expose] def canonAuthPTagQueryG (wd : WdT) {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod) :
    (t : AuthPTag) → Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod
  | .inl .x25519, e => inj (.inl .x25519) e
  | .inl .x25519Base, e => inj (.inl .x25519Base) e
  | .inl .isCanonical, e => inj (.inl .isCanonical) e
  | .inl .pow8, e => inj (.inl .pow8) e
  | .inl .sigPkGen, e => inj (.inl .sigPkGen) e
  | .inl (.sigSign m), e => inj (.inl (.sigSign W.sig)) (widenSigDomG wd m W.sig e)
  | .inl (.sigVerify m), e => inj (.inl (.sigVerify W.sig)) (widenSigDomG wd m W.sig e)
  | .inl .kemKeyGen, e => inj (.inl .kemKeyGen) e
  | .inl .kemEncaps, e => inj (.inl .kemEncaps) e
  | .inl .kemDecaps, e => inj (.inl .kemDecaps) e
  | .inl (.hkdfDerive96 m), e => inj (.inl (.hkdfDerive96 W.hkdf)) (wd m W.hkdf _ e)
  | .inr .rootCreateChain, e => inj (.inr .rootCreateChain) e
  | .inr .chainKdfSeed, e => inj (.inr .chainKdfSeed) e
  | .inr .chainKdfNext, e => inj (.inr .chainKdfNext) e
  | .inr (.spqrInitSend p c), e =>
      if h : p = W.spqrP ∧ c = W.spqrC then
        h.1 ▸ h.2 ▸ inj (.inr (.spqrInitSend W.spqrP W.spqrC)) e
      else
        .bind (inj (.inr (.spqrInitSend W.spqrP W.spqrC)) e)
          (.ret (.caseOpt (.var .zero) .none
            (.some (.pair (wd W.spqrP p _ (.fst (.var .zero)))
              (.pair (.fst (.snd (.var .zero)))
                (wd W.spqrC c _ (.snd (.snd (.var .zero)))))))))
  | .inr (.spqrInitRecv p c), e =>
      let e' := widenSpqrRecvDomG wd c W.spqrRecvC e
      if hp : p = W.spqrP then
        hp ▸ inj (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) e'
      else
        .bind (inj (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) e')
          (.ret (.caseOpt (.var .zero) .none
            (.some (.pair (wd W.spqrP p _ (.fst (.var .zero))) (.snd (.var .zero))))))
  | .inr (.deriveMsgKeys s), e => inj (.inr (.deriveMsgKeys W.dmk)) (widenDmkDomG wd s W.dmk e)
  | .inr (.aeadEnc a m c), e =>
      let e' := widenAeadDomG wd a m W.encA W.encM e
      if hc : c = W.encC then
        hc ▸ inj (.inr (.aeadEnc W.encA W.encM W.encC)) e'
      else
        .bind (inj (.inr (.aeadEnc W.encA W.encM W.encC)) e')
          (.ret (wd W.encC c _ (.var .zero)))
  | .inr (.aeadDec a c m), e =>
      let e' := widenAeadDomG wd a c W.decA W.decC e
      if hm : m = W.decM then
        hm ▸ inj (.inr (.aeadDec W.decA W.decC W.decM)) e'
      else
        .bind (inj (.inr (.aeadDec W.decA W.decC W.decM)) e')
          (.ret (.caseOpt (.var .zero) .none (.some (wd W.decM m _ (.var .zero)))))

theorem canonAuthPTagQuery_eq_G {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    canonAuthPTagQuery W inj t e = canonAuthPTagQueryG wdStd W inj t e := by
  rcases t with t | t <;> cases t <;> rfl

/-- **Kernel-reducible form of `canonAuthPrimC`** (all `widenPBE` replaced by `widenPBEX`). -/
theorem canonAuthPrimC_eq_X (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    canonAuthPrimC W c = mapQueryComp (fun g e =>
      canonAuthPTagQueryG wdX W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) c := by
  simp only [canonAuthPrimC, canonAuthPTagQuery_eq_G, wdStd_eq_wdX]

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX
