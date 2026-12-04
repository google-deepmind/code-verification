/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import

/-!
# Shadow Pass-Through Wrappers (E8 lane A2, shadow (A))

The hoisted `Auth` kind programs carry the state `σR × sh`. Here `σR` is the state of the
unhoisted program, byte-for-byte, and `sh` is the `p8` shadow of the ideal-session list. Every
arm that does not touch the ideal sessions is the unhoisted arm run on `σR`, with `sh` passed
through unchanged:

* `shadowArmC`: handle arms `a :: σR :: Γ → r × σR`. The arm runs under `compRename` in the
  environment `(a, σR, ρ)`, and the result is re-paired with the input `sh`.
* `shadowFstC`: consumers of the state, `σR :: Γ → r` (finish, challenge-done), run on `.fst`.
* `shadowInitC`: an initializer `Γ → u × σR`, extended with the initial shadow `sh0`.

Computationally these are trivial. They are separate definitions so that the cost, query and
refinement lemmas for them can be proved once and generically.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH

open _root_.ReductionDsl (Sig Ops Iface Ty Var Expr Comp)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (compRename)

variable {S : Sig} {O : Ops S} {ι : Type} {T : _root_.OracleSpec ι} {I : Iface S T}

/-- Renaming `(a, σR, ρ) ↪ (σR, a, σR × sh, ρ)`. -/
@[expose] def swapShadowRen {a σR σH : Ty S} {Γ : List (Ty S)} {t : Ty S} :
    Var (a :: σR :: Γ) t → Var (σR :: a :: σH :: Γ) t
  | .zero => .succ .zero
  | .succ .zero => .zero
  | .succ (.succ v) => .succ (.succ (.succ v))

/-- Renaming `(σR, ρ) ↪ (σR, σR × sh, ρ)`. -/
@[expose] def skipShadowRen {σR σH : Ty S} {Γ : List (Ty S)} {t : Ty S} :
    Var (σR :: Γ) t → Var (σR :: σH :: Γ) t
  | .zero => .zero
  | .succ v => .succ (.succ v)

/-- A handle arm over `σR` lifted to `σR × sh`: it runs on `.fst` of the state, and `sh` is
passed through. -/
@[expose] def shadowArmC {a σR sh r : Ty S} {Γ : List (Ty S)}
    (arm : Comp O I (a :: σR :: Γ) (.prod r σR)) :
    Comp O I (a :: .prod σR sh :: Γ) (.prod r (.prod σR sh)) :=
  .bind (.ret (.fst (.var (.succ .zero))))
    (.bind (compRename swapShadowRen arm)
      (.ret (.pair (.fst (.var .zero))
        (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero)))))))))

/-- A state consumer over `σR` lifted to `σR × sh`: it reads `.fst` of the state. -/
@[expose] def shadowFstC {σR sh r : Ty S} {Γ : List (Ty S)}
    (c : Comp O I (σR :: Γ) r) : Comp O I (.prod σR sh :: Γ) r :=
  .bind (.ret (.fst (.var .zero))) (compRename skipShadowRen c)

/-- An initializer over `σR` extended with the initial shadow `sh0`. -/
@[expose] def shadowInitC {u σR sh : Ty S} {Γ : List (Ty S)}
    (c : Comp O I Γ (.prod u σR)) (sh0 : Expr O (.prod u σR :: Γ) sh) :
    Comp O I Γ (.prod u (.prod σR sh)) :=
  .bind c (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) sh0)))

/-- Renaming `(a, σR, sh, ρ) ↪ (sh, σR, a, σR × sh, ρ)`: the environment of a shadow-reading
pre-step, inside `shadowBindC`/`shadowBind2C`. -/
@[expose] def shPreRen {a σR sh σH : Ty S} {Γ : List (Ty S)} {t : Ty S} :
    Var (a :: σR :: sh :: Γ) t → Var (sh :: σR :: a :: σH :: Γ) t
  | .zero => .succ (.succ .zero)
  | .succ .zero => .succ .zero
  | .succ (.succ .zero) => .zero
  | .succ (.succ (.succ v)) => .succ (.succ (.succ (.succ v)))

/-- Renaming `(u, a, σR, ρ) ↪ (u, p, sh, σR, a, σR × sh, ρ)`: the environment of an unhoisted
post-step, inside `shadowBindC`/`shadowBind2C`. -/
@[expose] def shPostRen {u a σR p sh σH : Ty S} {Γ : List (Ty S)} {t : Ty S} :
    Var (u :: a :: σR :: Γ) t → Var (u :: p :: sh :: σR :: a :: σH :: Γ) t
  | .zero => .zero
  | .succ .zero => .succ (.succ (.succ (.succ .zero)))
  | .succ (.succ .zero) => .succ (.succ (.succ .zero))
  | .succ (.succ (.succ v)) => .succ (.succ (.succ (.succ (.succ (.succ v)))))

/-- An online arm over `σR × sh` built from a shadow-reading pre-step and an unhoisted post-step.
`pre` sees `(a, σR, sh)` and returns its result `t` with the updated shadow; `post` is the
unhoisted continuation over `(t, a, σR)`. The final state pairs `post`'s `σR` with the shadow
returned by `pre`. -/
@[expose] def shadowBindC {a σR sh t r : Ty S} {Γ : List (Ty S)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp O I (t :: a :: σR :: Γ) (.prod r σR)) :
    Comp O I (a :: .prod σR sh :: Γ) (.prod r (.prod σR sh)) :=
  .bind (.ret (.fst (.var (.succ .zero))))
    (.bind (.ret (.snd (.var (.succ (.succ .zero)))))
      (.bind (compRename shPreRen pre)
        (.bind (.bind (.ret (.fst (.var .zero))) (compRename shPostRen post))
          (.ret (.pair (.fst (.var .zero))
            (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero)))))))))

/-- `shadowBindC` for an unhoisted arm of the shape `.bind (.bind pre post1) post2`. -/
@[expose] def shadowBind2C {a σR sh t r₁ r : Ty S} {Γ : List (Ty S)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post1 : Comp O I (t :: a :: σR :: Γ) r₁)
    (post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR)) :
    Comp O I (a :: .prod σR sh :: Γ) (.prod r (.prod σR sh)) :=
  .bind (.ret (.fst (.var (.succ .zero))))
    (.bind (.ret (.snd (.var (.succ (.succ .zero)))))
      (.bind (compRename shPreRen pre)
        (.bind (.bind (.bind (.ret (.fst (.var .zero))) (compRename shPostRen post1))
            (compRename shPostRen post2))
          (.ret (.pair (.fst (.var .zero))
            (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero)))))))))

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
