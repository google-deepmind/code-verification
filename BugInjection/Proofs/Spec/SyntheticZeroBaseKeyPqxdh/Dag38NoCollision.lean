/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits

/-!
# Low-Memory `noCandCollision38Bool` Certificate for `ZeroBaseKeyPqxdhCli`

Proves `PreKey3CallSpec.noCandCollision38Bool zbkExtraCands = true` in ~5s and ~2.1 GiB RSS by
forcing all 256 leaves of the 2-byte candidate trie once (`withForcedTrieLocal`) on the concrete
literal lists from `Dag38KdfLits`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38NoCollision

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry candPairSafe noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (allDagCands38 anchorSfxs38 anchorSfxs38Of noCandCollision38Bool noCandCollision38Bool_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA (ck0Lit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
  (allDagCands38_eq anchorSfxs38_eq coreSingleCands38Lit tailDagCands38Lit zbkExtraCandsLit
   zbkExtraCands_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (firstTwoBytesKey)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (Trie emptyTrie forceTrieOnce_eq trieBucket trieInsert withForcedList withForcedList_eq)

set_option maxRecDepth 200000

private def withForcedTrieLocal {α β : Type} : Trie α → (Trie α → β) → β
  | .leaf bs, k => withForcedList bs [] (fun bs' => k (.leaf bs'))
  | .branch lo hi, k =>
    withForcedTrieLocal lo (fun lo' => withForcedTrieLocal hi (fun hi' => k (.branch lo' hi')))

private theorem withForcedTrieLocal_eq {α : Type} :
    ∀ (t : Trie α) {β : Type} (k : Trie α → β), withForcedTrieLocal t k = k t
  | .leaf bs, _, k => by
    dsimp only [withForcedTrieLocal]
    rw [withForcedList_eq, List.reverse_nil, List.nil_append]
  | .branch lo hi, _, k => by
    dsimp only [withForcedTrieLocal]
    rw [withForcedTrieLocal_eq lo, withForcedTrieLocal_eq hi]

private def fastNoCandCollision (newCs proxyCs : List CandEntry) (anchorSfxs : List HwBytes) :
    Bool :=
  (newCs.all fun c₁ =>
    !c₁.ai || anchorSfxs.all fun sfx =>
      !(decide (sfx.length ≤ c₁.bytes.length) &&
        (c₁.bytes.drop (c₁.bytes.length - sfx.length) == sfx))) &&
  withForcedTrieLocal
    ((proxyCs ++ newCs).foldl
      (fun mt c => trieInsert mt (firstTwoBytesKey c.bytes) c) (emptyTrie 8))
    fun memoTrie =>
      newCs.all fun c₁ =>
        (trieBucket memoTrie (firstTwoBytesKey c₁.bytes)).all fun c₂ =>
          candPairSafe c₁ c₂

private theorem noCandCollisionHsBool_eq_fast (newCs proxyCs : List CandEntry)
    (anchorSfxs : List HwBytes) :
    noCandCollisionHsBool newCs proxyCs anchorSfxs =
      fastNoCandCollision newCs proxyCs anchorSfxs := by
  unfold noCandCollisionHsBool fastNoCandCollision
  rw [withForcedList_eq, List.reverse_nil, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq, withForcedTrieLocal_eq]

private theorem zbk_fastNoCandCollision :
    fastNoCandCollision
      ((coreSingleCands38Lit ++ tailDagCands38Lit) ++ zbkExtraCandsLit)
      (coreSingleCands38Lit ++ tailDagCands38Lit)
      (anchorSfxs38Of ck0Lit) = true := by
  decide +kernel

public section

set_option autoImplicit false

abbrev zbkExtraCands : List CandEntry := Dag38KdfLits.zbkExtraCands

theorem zbk_noCandCollision :
    noCandCollision38Bool zbkExtraCands = true := by
  have h1 : noCandCollision38Bool zbkExtraCands =
      noCandCollisionHsBool (allDagCands38 ++ zbkExtraCands) allDagCands38 anchorSfxs38 :=
    noCandCollision38Bool_eq zbkExtraCands
  have h2 : noCandCollisionHsBool (allDagCands38 ++ zbkExtraCands) allDagCands38 anchorSfxs38 =
      noCandCollisionHsBool
        ((coreSingleCands38Lit ++ tailDagCands38Lit) ++ zbkExtraCandsLit)
        (coreSingleCands38Lit ++ tailDagCands38Lit)
        (anchorSfxs38Of ck0Lit) := by
    refine @Eq.rec _ allDagCands38
      (fun d _ => noCandCollisionHsBool (allDagCands38 ++ zbkExtraCands) allDagCands38 anchorSfxs38 =
        noCandCollisionHsBool (d ++ zbkExtraCandsLit) d (anchorSfxs38Of ck0Lit)) ?_ _
      allDagCands38_eq
    refine @Eq.rec _ anchorSfxs38
      (fun a _ => noCandCollisionHsBool (allDagCands38 ++ zbkExtraCands) allDagCands38 anchorSfxs38 =
        noCandCollisionHsBool (allDagCands38 ++ zbkExtraCandsLit) allDagCands38 a) ?_ _
      anchorSfxs38_eq
    exact @Eq.rec _ Dag38KdfLits.zbkExtraCands
      (fun e _ => noCandCollisionHsBool (allDagCands38 ++ zbkExtraCands) allDagCands38 anchorSfxs38 =
        noCandCollisionHsBool (allDagCands38 ++ e) allDagCands38 anchorSfxs38) rfl _
      zbkExtraCands_eq
  exact (h1.trans (h2.trans (noCandCollisionHsBool_eq_fast _ _ _))).trans zbk_fastNoCandCollision

end

end Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38NoCollision
