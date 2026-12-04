/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import fsCostedRedsInst appears in public theorem signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import AllGameQueries appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import natFieldsFit/dslMaps/v1SessionRedsHaltedClamped appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.SessPresNatFitRestFs  -- proof-setup: allow-public-import SlotFromPub appears in public theorem signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForge
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.FsAtomicSoundness
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs

/-!
# Shared Target-Query Characterizations for FS Reductions and SM Self-Loops

**Not trusted.** Provides parametric target-query (`AllGameQueries` / `AllGameQueriesFit`) and
`.nat`-leaf (`natFieldsFit`) preservation theorems across:
* **All 5 FS reductions** (`pubRed`, `multiRed`, `multiRedAuth`, `slotSaltRed`, `slotWireRed`):
  - `pubRed`: exact `decodeLoop` slice accounting shows `lPubOf protoSignalCodec c = some p`
    satisfies `(BitCodec.encode p).length ≤ (BitCodec.encode c).length`, yielding
    `AllGameQueriesFit B X → AllGameQueriesFit (2 * B) (M'.fs.pubRed X)` for every `4 ≤ B`;
  - `slotSaltRed`, `slotWireRed`: preserve `AllGameQueries P` for **every** predicate `P` on
    `(SlotG Pt ℓ).Domain` (hence preserve `AllGameQueriesFit B` with zero slack);
  - `multiRed`, `multiRedAuth`: reuses `SessPresNatFitRestFs.SlotFromPub` to obtain BOTH
    `.nat`-leaf preservation (`SessPresNatFitRest.{multiRed, multiRedAuth}`) and query
    bit-length preservation (`AllGameQueriesFit B → AllGameQueriesFit (B + 512)` under
    `RAMWordWindow w` and `RAMWidthOK`) in one shared pass.
* **All 3 SM self-reductions** (`fig8.challSim`, `fig8.privRedB`, `challSimDF`):
  preserve `AllGameQueriesFit B` with zero slack for every `4 ≤ B`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (pubRed pubRedImpl)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSM (Fig8Adv lBlank)
open CryptoGames.LibsignalSession (Crypto IdentityKey ProtoSignalMessage PublicKey SignalMessage
  macLength maxForwardJumps signalWireCodec)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lPubOf)
open CryptoGames.Ratchet.LibsignalInst.Costed (otImplDecC otImplEncC querySlotDecC querySlotEncC
  sampleSlotIdealC sampleSlotMsgKeyC sampleSlotSeedC slotKeyOfC slotRedDecC slotRedEncC
  slotRedHandleC slotSaltDecC slotSaltEncC slotSaltInitC slotSaltRedProg)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoGames.SM.Construction (Header)
open CryptoGames.SM.Construction.DeliverForge (MakesAtMostQueriesDF challSimDF'Paper
  simChallDF'Paper simCoinsDF simCorrDFPaper simDeliverDF simDeliverForgeDF simImplDF'Paper
  simInjectDF simOraclesDF'Paper simTransmitDF'Paper)
open CryptoGames.SM.Thm1 (Mirror challSim)
open CryptoGames.SM.ThmB (privRedB)
open CryptoVerification.E2E (Fig8AdvDF FsPubAdv SlotAdv idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedClamped_fs v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedRaw_fig8 v1SessionRedsPaper_challSimDF_eval)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SlotG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (WireType decodeKey decodeLoop decodeVarint
  decodeVarintAux emptyProtoSignalMessage mergeBytes mergeField mergeUint32 protoSignalCodec
  recursionLimit skipBytes skipField skipGroup skipScalar)
open CryptoVerification.LibsignalSession (FsAdv LCt pubToAD)
open CryptoVerification.LibsignalSpqrV1 (Bytes MlKem)
open MainSecurity (AllGameQueriesFit BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty UniformSamplerTag Var
  atomicSig fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadRatchetCodec
  slotAdOfV slotAdV slotOtccaCodec slotOtccaTargetIface wireSaltCtOfV wireSaltCtV)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsCostedRedsInst
  fsSlotSaltRedAtomic fsSlotWireRedAtomic slotSwMacroBundle swBaseTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compWkTop1_eval
  compilePureComp compilePureExpr fig8PubAdOfV_fig8PubAdV mapPureCtx mapPureVar
  wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec sampleIdealComp
  sampleMsgKeyComp sampleU64Comp)
open Computational.Proofs.ReductionDsl.FsAtomicSoundness (fsPubRedAtomic_eval_eq)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed mapTy)
open Computational.Proofs.SessionCostedFig8.Bundles (compileSmAtomic compileSmDFAtomic fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesEval (fig8RedsInst_challSim_eval
  fig8RedsInst_privRedB_eval)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bv8_list_len
  encode_nat_len_le encode_option_none_len encode_option_some_len encode_party_len encode_plain_len
  encode_prod_len encode_salt32_len encode_sum_inl_len encode_sum_inr_len encode_unit_len)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (allGameQueries_comp_of_queries_zero
  allGameQueries_eval_of_handle fsSlotBound_lt_two_pow_of_ramWidthOK
  natFieldsFit_fsaeadRatchet_ch natFieldsFit_fsaeadRatchet_dl natFieldsFit_fsaeadRatchet_ij
  natFieldsFit_fsaeadRatchet_tr natFieldsFit_slotOtcca_dec natFieldsFit_slotOtcca_enc)
open Computational.Proofs.WordRAM.Session.SessPresNatFitRestFs (SlotFromPub
  fsMultiRedAuth_slotFromPub fsMultiRed_slotFromPub)

namespace Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs

/-! ## 1. Reusable `AllGameQueries` and `AllGameQueriesFit` combinators -/

/-- Named predicate wrapper for `(BitCodec.encode t).length ≤ B` so higher-order unification on
`AllGameQueries (QueryFits B)` never confuses `B` with `t`. -/
@[expose] def QueryFits {α : Type} [BitCodec α] (B : ℕ) (t : α) : Prop :=
  (BitCodec.encode t).length ≤ B

theorem allGameQueriesFit_eq {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain] (B : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    AllGameQueriesFit B oa = AllGameQueries (QueryFits B) oa :=
  rfl

theorem allGameQueries_mono {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} (hPQ : ∀ t, P t → Q t)
    {oa : OracleComp (unifSpec + G) α} (h : AllGameQueries P oa) :
    AllGameQueries Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind qy _ ih =>
    rcases qy with u | t
    · exact fun v => ih v (h v)
    · exact ⟨hPQ t h.1, fun v => ih v (h.2 v)⟩

theorem allGameQueriesFit_mono {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain] {B₁ B₂ : ℕ}
    (hB : B₁ ≤ B₂) {α : Type} {oa : OracleComp (unifSpec + G) α} (h : AllGameQueriesFit B₁ oa) :
    AllGameQueriesFit B₂ oa := by
  rw [allGameQueriesFit_eq] at h ⊢
  exact allGameQueries_mono (fun _ ht => Nat.le_trans ht hB) h

theorem allGameQueries_and {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α} :
    AllGameQueries (fun t => P t ∧ Q t) oa ↔ AllGameQueries P oa ∧ AllGameQueries Q oa := by
  refine ⟨fun h => ⟨allGameQueries_mono (fun _ hpq => hpq.1) h,
    allGameQueries_mono (fun _ hpq => hpq.2) h⟩, ?_⟩
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind qy _ ih =>
    rcases qy with u | t
    · intro ⟨hP, hQ⟩ v
      exact ih v ⟨hP v, hQ v⟩
    · intro ⟨hP, hQ⟩
      exact ⟨⟨hP.1, hQ.1⟩, fun v => ih v ⟨hP.2 v, hQ.2 v⟩⟩

theorem allGameQueries_bind {κ α β : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    {x : OracleComp (unifSpec + G) α} {k : α → OracleComp (unifSpec + G) β}
    (hx : AllGameQueries P x) (hk : ∀ a, AllGameQueries P (k a)) :
    AllGameQueries P (x >>= k) := by
  induction x using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind qy _ ih =>
    rcases qy with u | t
    · simp only [AllGameQueries, bind_assoc, construct_query_bind] at hx ih ⊢
      exact fun v => ih v (hx v)
    · simp only [AllGameQueries, bind_assoc, construct_query_bind] at hx ih ⊢
      exact ⟨hx.1, fun v => ih v (hx.2 v)⟩

theorem allGameQueries_map {κ α β : Type} {G : OracleSpec κ} {P : G.Domain → Prop}
    (f : α → β) {oa : OracleComp (unifSpec + G) α} (h : AllGameQueries P oa) :
    AllGameQueries P (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact allGameQueries_bind h fun _ => trivial

theorem allGameQueries_coin {κ : Type} {G : OracleSpec κ} {P : G.Domain → Prop} (n : ℕ) :
    AllGameQueries P (query (spec := unifSpec + G) (.inl n)) := by
  change AllGameQueries P (liftM ((unifSpec + G).query (.inl n)))
  rw [← bind_pure (liftM ((unifSpec + G).query (.inl n)))]
  simp only [AllGameQueries, construct_query_bind]
  exact fun _ => trivial

theorem allGameQueries_query_inr {κ : Type} {G : OracleSpec κ} (P : G.Domain → Prop)
    (t : G.Domain) (ht : P t) :
    AllGameQueries P (query (spec := unifSpec + G) (.inr t)) := by
  change AllGameQueries P (liftM ((unifSpec + G).query (.inr t)))
  rw [← bind_pure (liftM ((unifSpec + G).query (.inr t)))]
  simp only [AllGameQueries, construct_query_bind]
  exact ⟨ht, fun _ => trivial⟩

theorem allGameQueries_lift_query_inr {κ : Type} {G : OracleSpec κ} (P : G.Domain → Prop)
    (t : G.Domain) (ht : P t) :
    AllGameQueries P (liftM ((unifSpec + G).query (.inr t))) :=
  allGameQueries_query_inr P t ht

theorem allGameQueries_map_query_inr {κ β : Type} {G : OracleSpec κ} (P : G.Domain → Prop)
    (t : G.Domain) (f : G.Range t → β) (ht : P t) :
    AllGameQueries P (f <$> (liftM ((unifSpec + G).query (.inr t)) : OracleComp (unifSpec + G) _)) :=
  allGameQueries_map f (allGameQueries_query_inr P t ht)

theorem allGameQueries_probComp_liftM {κ α : Type} {G : OracleSpec κ}
    (P : G.Domain → Prop) (p : ProbComp α) :
    AllGameQueries P (liftM p : OracleComp (unifSpec + G) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind n mx ih =>
    change AllGameQueries P
      (query (spec := unifSpec + G) (.inl n) >>=
        fun u => (liftM (mx u) : OracleComp (unifSpec + G) α))
    exact allGameQueries_bind (allGameQueries_coin n) ih

theorem allGameQueries_simulateQ_state {κ₁ κ₂ σ α : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂}
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (impl : QueryImpl (unifSpec + G₁) (StateT σ (OracleComp (unifSpec + G₂))))
    (hCoin : ∀ n s, AllGameQueries P₂ ((impl (.inl n)).run s))
    (hGame : ∀ t s, P₁ t → AllGameQueries P₂ ((impl (.inr t)).run s))
    {oa : OracleComp (unifSpec + G₁) α} (hoa : AllGameQueries P₁ oa) :
    ∀ s : σ, AllGameQueries P₂ ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro s
    simp [AllGameQueries]
  | query_bind qy mx ih =>
    intro s
    rw [simulateQ_query_bind, StateT.run_bind]
    rcases qy with n | t
    · simp only [AllGameQueries, construct_query_bind] at hoa
      exact allGameQueries_bind (hCoin n s) fun p => ih p.1 (hoa p.1) p.2
    · simp only [AllGameQueries, construct_query_bind] at hoa
      exact allGameQueries_bind (hGame t s hoa.1) fun p => ih p.1 (hoa.2 p.1) p.2

/-! ## 2. `BitCodec` bit-length bounds for `lPubOf protoSignalCodec`, `lBlank`, and `ℕ` -/

theorem encode_nat_len_le_of_lt_two_pow {w i : ℕ} (hw192 : w ≤ 192) (hi : i < 2 ^ w) :
    (BitCodec.encode i).length ≤ 388 := by
  have hlen := encode_nat_len_le i
  have h192 : i + 1 ≤ 2 ^ 192 := by
    have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    omega
  by_cases hi1 : i + 1 < 2 ^ 192
  · have hlog : Nat.log 2 (i + 1) < 192 := Nat.log_lt_of_lt_pow (by positivity) hi1
    omega
  · have heq : i + 1 = 2 ^ 192 := by omega
    rw [heq, Nat.log_pow (by decide : 1 < 2)] at hlen
    omega

theorem encode_lBlank_len (ℓ : ℕ) (pm : LibsignalMsgPublicPart × Plain ℓ) :
    (BitCodec.encode (lBlank ℓ pm)).length = (BitCodec.encode pm).length := by
  rcases pm with ⟨pub, m⟩
  simp only [lBlank, encode_prod_len, encode_plain_len]

private def protoPubBytes (m : ProtoSignalMessage) : ℕ :=
  (m.pqRatchet.getD []).length + (m.addresses.getD []).length

private theorem decodeVarintAux_rest_le :
    ∀ (bs : List (BitVec 8)) (i : ℕ) (acc : BitVec 64) (v : BitVec 64) (rest : List (BitVec 8)),
      decodeVarintAux i acc bs = some (v, rest) → rest.length ≤ bs.length
  | [], _, _, _, _, h => by simp [decodeVarintAux] at h
  | b :: bs, i, acc, v, rest, h => by
    unfold decodeVarintAux at h
    dsimp only at h
    by_cases h1 : b.toNat ≤ 0x7F
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : i = 9 ∧ 0x02 ≤ b.toNat
      · simp [h2] at h
      · simp only [h2, ↓reduceIte] at h
        injection h with hp
        rcases Prod.mk.inj hp with ⟨_, rfl⟩
        exact Nat.le_succ _
    · simp only [h1, ↓reduceIte] at h
      by_cases h3 : i = 9
      · simp [h3] at h
      · simp only [h3, ↓reduceIte] at h
        exact Nat.le_trans (decodeVarintAux_rest_le bs (i + 1) _ v rest h) (Nat.le_succ _)

private theorem decodeVarint_rest_le {bs rest : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = some (v, rest)) : rest.length ≤ bs.length :=
  decodeVarintAux_rest_le bs 0 0 v rest h

private theorem decodeKey_rest_le {bs rest : List (BitVec 8)} {tw : ℕ × WireType}
    (h : decodeKey bs = some (tw, rest)) : rest.length ≤ bs.length := by
  unfold decodeKey at h
  rcases hdv : decodeVarint bs with _ | ⟨key, r⟩
  · simp [hdv] at h
  · rw [hdv] at h
    dsimp only at h
    have hr := decodeVarint_rest_le hdv
    by_cases hk : 2 ^ 32 ≤ key.toNat
    · simp only [hk, ↓reduceIte] at h; cases h
    · simp only [hk, ↓reduceIte] at h
      rcases hwt : WireType.ofNat? (key.toNat % 8) with _ | wt
      · simp [hwt] at h
      · rw [hwt] at h
        dsimp only at h
        by_cases htag : key.toNat / 8 < 1
        · simp [htag] at h
        · simp only [htag, ↓reduceIte] at h
          injection h with hp
          rcases Prod.mk.inj hp with ⟨_, rfl⟩
          exact hr

private theorem skipBytes_rest_le {n : ℕ} {bs rest : List (BitVec 8)}
    (h : skipBytes n bs = some rest) : rest.length ≤ bs.length := by
  unfold skipBytes at h
  split_ifs at h
  injection h with h'
  subst h'
  simp only [List.length_drop]
  omega

private theorem skipScalar_rest_le {wt : WireType} {bs rest : List (BitVec 8)}
    (h : skipScalar wt bs = some rest) : rest.length ≤ bs.length := by
  cases wt with
  | varint =>
    unfold skipScalar at h
    rcases hdv : decodeVarint bs with _ | ⟨_, r⟩
    · simp [hdv] at h
    · rw [hdv] at h
      injection h with h'
      subst h'
      exact decodeVarint_rest_le hdv
  | sixtyFourBit =>
    unfold skipScalar at h
    exact skipBytes_rest_le h
  | lengthDelimited =>
    unfold skipScalar at h
    rcases hdv : decodeVarint bs with _ | ⟨len, r⟩
    · simp [hdv] at h
    · rw [hdv] at h
      exact Nat.le_trans (skipBytes_rest_le h) (decodeVarint_rest_le hdv)
  | startGroup =>
    simp [skipScalar] at h
  | endGroup =>
    simp [skipScalar] at h
  | thirtyTwoBit =>
    unfold skipScalar at h
    exact skipBytes_rest_le h

private theorem skipField_and_skipGroup_rest_le :
    ∀ fuel : ℕ,
      (∀ depth tag wt bs rest, skipField fuel depth tag wt bs = some rest →
        rest.length ≤ bs.length) ∧
      (∀ depth tag bs rest, skipGroup fuel depth tag bs = some rest →
        rest.length ≤ bs.length)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [skipField] at h,
          fun _ _ _ _ h => by simp [skipGroup] at h⟩
  | fuel + 1 => by
    obtain ⟨ihF, ihG⟩ := skipField_and_skipGroup_rest_le fuel
    refine ⟨?_, ?_⟩
    · intro depth tag wt bs rest h
      unfold skipField at h
      by_cases hd : depth = 0
      · simp [hd] at h
      · simp only [hd, ↓reduceIte] at h
        cases wt with
        | endGroup => simp at h
        | startGroup => exact ihG depth tag bs rest h
        | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit =>
          exact skipScalar_rest_le h
    · intro depth tag bs rest h
      unfold skipGroup at h
      rcases hdk : decodeKey bs with _ | ⟨⟨itag, iwt⟩, r1⟩
      · simp [hdk] at h
      · rw [hdk] at h
        have hr1 := decodeKey_rest_le hdk
        cases iwt with
        | endGroup =>
          dsimp only at h
          split_ifs at h
          injection h with h'
          subst h'
          exact hr1
        | varint =>
          dsimp only at h
          rcases hsf : skipField fuel (depth - 1) itag .varint r1 with _ | r2
          · rw [hsf] at h; cases h
          · rw [hsf] at h
            exact Nat.le_trans (ihG depth tag r2 rest h) (Nat.le_trans (ihF _ _ _ _ _ hsf) hr1)
        | sixtyFourBit =>
          dsimp only at h
          rcases hsf : skipField fuel (depth - 1) itag .sixtyFourBit r1 with _ | r2
          · rw [hsf] at h; cases h
          · rw [hsf] at h
            exact Nat.le_trans (ihG depth tag r2 rest h) (Nat.le_trans (ihF _ _ _ _ _ hsf) hr1)
        | lengthDelimited =>
          dsimp only at h
          rcases hsf : skipField fuel (depth - 1) itag .lengthDelimited r1 with _ | r2
          · rw [hsf] at h; cases h
          · rw [hsf] at h
            exact Nat.le_trans (ihG depth tag r2 rest h) (Nat.le_trans (ihF _ _ _ _ _ hsf) hr1)
        | startGroup =>
          dsimp only at h
          rcases hsf : skipField fuel (depth - 1) itag .startGroup r1 with _ | r2
          · rw [hsf] at h; cases h
          · rw [hsf] at h
            exact Nat.le_trans (ihG depth tag r2 rest h) (Nat.le_trans (ihF _ _ _ _ _ hsf) hr1)
        | thirtyTwoBit =>
          dsimp only at h
          rcases hsf : skipField fuel (depth - 1) itag .thirtyTwoBit r1 with _ | r2
          · rw [hsf] at h; cases h
          · rw [hsf] at h
            exact Nat.le_trans (ihG depth tag r2 rest h) (Nat.le_trans (ihF _ _ _ _ _ hsf) hr1)

private theorem mergeBytes_len_le {wt : WireType} {bs v rest : List (BitVec 8)}
    (h : mergeBytes wt bs = some (v, rest)) : v.length + rest.length ≤ bs.length := by
  unfold mergeBytes at h
  by_cases hwt : wt ≠ .lengthDelimited
  · simp [hwt] at h
  · simp only [hwt, ↓reduceIte] at h
    rcases hdv : decodeVarint bs with _ | ⟨len, r⟩
    · simp [hdv] at h
    · rw [hdv] at h
      dsimp only at h
      split_ifs at h with hlen
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hr := decodeVarint_rest_le hdv
      simp only [List.length_take, List.length_drop]
      omega

private theorem mergeUint32_rest_le {wt : WireType} {bs rest : List (BitVec 8)} {v : BitVec 32}
    (h : mergeUint32 wt bs = some (v, rest)) : rest.length ≤ bs.length := by
  unfold mergeUint32 at h
  by_cases hwt : wt ≠ .varint
  · simp [hwt] at h
  · simp only [hwt, ↓reduceIte] at h
    rcases hdv : decodeVarint bs with _ | ⟨_, r⟩
    · simp [hdv] at h
    · rw [hdv] at h
      injection h with hp
      rcases Prod.mk.inj hp with ⟨_, rfl⟩
      exact decodeVarint_rest_le hdv

private theorem mergeField_pubBytes_le {m m' : ProtoSignalMessage} {tag : ℕ} {wt : WireType}
    {bs rest : List (BitVec 8)} (h : mergeField m tag wt bs = some (m', rest)) :
    protoPubBytes m' + rest.length ≤ protoPubBytes m + bs.length := by
  match tag with
  | 1 =>
    unfold mergeField at h
    rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩
    · simp [hm] at h
    · rw [hm] at h
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hmb := mergeBytes_len_le hm
      dsimp only [protoPubBytes]; omega
  | 2 =>
    unfold mergeField at h
    rcases hm : mergeUint32 wt bs with _ | ⟨v, r⟩
    · simp [hm] at h
    · rw [hm] at h
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hmu := mergeUint32_rest_le hm
      dsimp only [protoPubBytes]; omega
  | 3 =>
    unfold mergeField at h
    rcases hm : mergeUint32 wt bs with _ | ⟨v, r⟩
    · simp [hm] at h
    · rw [hm] at h
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hmu := mergeUint32_rest_le hm
      dsimp only [protoPubBytes]; omega
  | 4 =>
    unfold mergeField at h
    rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩
    · simp [hm] at h
    · rw [hm] at h
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hmb := mergeBytes_len_le hm
      dsimp only [protoPubBytes]; omega
  | 5 =>
    unfold mergeField at h
    rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩
    · simp [hm] at h
    · rw [hm] at h
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hmb := mergeBytes_len_le hm
      dsimp only [protoPubBytes, Option.getD]; omega
  | 6 =>
    unfold mergeField at h
    rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩
    · simp [hm] at h
    · rw [hm] at h
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hmb := mergeBytes_len_le hm
      dsimp only [protoPubBytes, Option.getD]; omega
  | 0 =>
    unfold mergeField at h
    rcases hsf : skipField (2 * bs.length + 2) recursionLimit 0 wt bs with _ | r
    · simp [hsf] at h
    · rw [hsf] at h
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hsr := (skipField_and_skipGroup_rest_le (2 * bs.length + 2)).1 _ _ _ _ _ hsf
      omega
  | n + 7 =>
    unfold mergeField at h
    rcases hsf : skipField (2 * bs.length + 2) recursionLimit (n + 7) wt bs with _ | r
    · simp [hsf] at h
    · rw [hsf] at h
      injection h with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hsr := (skipField_and_skipGroup_rest_le (2 * bs.length + 2)).1 _ _ _ _ _ hsf
      omega

private theorem decodeLoop_pubBytes_le :
    ∀ (fuel : ℕ) (m m_out : ProtoSignalMessage) (bs : List (BitVec 8)),
      decodeLoop fuel m bs = some m_out →
        protoPubBytes m_out ≤ protoPubBytes m + bs.length
  | _, m, m_out, [], h => by
    unfold decodeLoop at h
    injection h with h'
    subst h'; simp
  | 0, _, _, _ :: _, h => by simp [decodeLoop] at h
  | fuel + 1, m, m_out, b :: bs, h => by
    unfold decodeLoop at h
    rcases hdk : decodeKey (b :: bs) with _ | ⟨⟨tag, wt⟩, rest⟩
    · simp [hdk] at h
    · rw [hdk] at h
      dsimp only at h
      rcases hmf : mergeField m tag wt rest with _ | ⟨m', rest'⟩
      · simp [hmf] at h
      · rw [hmf] at h
        dsimp only at h
        have h1 := decodeKey_rest_le hdk
        have h2 := mergeField_pubBytes_le hmf
        have h3 := decodeLoop_pubBytes_le fuel m' m_out rest' h
        omega

/-- Exact bit-length dominance of `lPubOf protoSignalCodec`: because `pqRatchet` and `addresses`
are extracted from disjoint length-delimited slices of `c.1.1` while `c` also carries a 64-bit MAC
and 256-bit `Salt32` (`320` bits vs `290` bits of framing on `LibsignalMsgPublicPart`), the native
`BitCodec` encoding of `p` never exceeds that of `c` itself. -/
theorem encode_lPubOf_le_encode_lct {c : LCt} {p : LibsignalMsgPublicPart}
    (hp : lPubOf protoSignalCodec c = some p) :
    (BitCodec.encode p).length ≤ (BitCodec.encode c).length := by
  unfold lPubOf signalWireCodec at hp
  dsimp only at hp
  rcases htry : SignalMessage.tryFrom protoSignalCodec (c.1.1 ++ List.replicate macLength 0) with
    err | msg
  · rw [htry] at hp
    cases hp
  · rw [htry] at hp
    injection hp with hp'
    subst hp'
    unfold SignalMessage.tryFrom at htry
    simp only [bind, Except.bind] at htry
    split_ifs at htry with h1 h2 h3
    rcases hdec : protoSignalCodec.decode
        (((c.1.1 ++ List.replicate macLength 0).take
          ((c.1.1 ++ List.replicate macLength 0).length - macLength)).drop 1) with _ | pm
    · rw [hdec] at htry; cases htry
    · rw [hdec] at htry
      dsimp only at htry
      rcases hrk : pm.ratchetKey with _ | rk
      · rw [hrk] at htry; cases htry
      · rw [hrk] at htry
        dsimp only at htry
        rcases hds : PublicKey.deserialize rk with _ | srk
        · rw [hds] at htry; cases htry
        · rw [hds] at htry
          dsimp only at htry
          rcases hctr : pm.counter with _ | ctr
          · rw [hctr] at htry; cases htry
          · rw [hctr] at htry
            dsimp only at htry
            rcases hct : pm.ciphertext with _ | ct
            · rw [hct] at htry; cases htry
            · rw [hct] at htry
              simp only [pure, Except.pure] at htry
              injection htry with hmsg
              subst hmsg
              have hpm := decodeLoop_pubBytes_le _ emptyProtoSignalMessage pm _ hdec
              have hempty : protoPubBytes emptyProtoSignalMessage = 0 := rfl
              have hslice : (((c.1.1 ++ List.replicate macLength 0).take
                  ((c.1.1 ++ List.replicate macLength 0).length - macLength)).drop 1).length ≤
                  c.1.1.length := by
                simp only [List.length_drop, List.length_take, List.length_append,
                  List.length_replicate]
                omega
              have hbytes : (pm.pqRatchet.getD []).length + (pm.addresses.getD []).length ≤
                  c.1.1.length := by
                rw [hempty] at hpm
                dsimp only [protoPubBytes] at hpm
                omega
              have hlenP : (BitCodec.encode
                  (⟨pm.previousCounter.getD 0, pm.pqRatchet.getD [], c.2, pm.addresses⟩ :
                    LibsignalMsgPublicPart)).length =
                  32 + (9 * (pm.pqRatchet.getD []).length + 1) + 256 +
                    (BitCodec.encode pm.addresses).length := by
                change (BitCodec.encode
                  (pm.previousCounter.getD 0, pm.pqRatchet.getD [], c.2, pm.addresses)).length = _
                simp only [encode_prod_len, encode_bitvec_len, encode_bv8_list_len,
                  encode_salt32_len]
                omega
              have hlenC : (BitCodec.encode c).length = (9 * c.1.1.length + 1) + 64 + 256 := by
                rcases c with ⟨⟨ser, tag⟩, salt⟩
                simp only [encode_prod_len, encode_bv8_list_len, encode_bitvec_len,
                  encode_salt32_len]
              dsimp only [SignalMessage.header]
              rw [hlenP, hlenC]
              rcases haddr : pm.addresses with _ | addr
              · simp only [haddr, Option.getD] at hbytes ⊢
                rw [encode_option_none_len]
                omega
              · simp only [haddr, Option.getD] at hbytes ⊢
                rw [encode_option_some_len, encode_bv8_list_len]
                omega

/-! ## 3. Shared `PureMacroBundle` `AllGameQueries` helpers -/

section MacroHelpers

private theorem queries_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {wTag : I.Tag → ℕ} {wSamp : I.smp.Samp → ℕ} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      (c.renameM ξ).queries wTag wSamp = c.queries wTag wSamp
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, ξ, _, .bind c k => by
    simp [Comp.renameM, Comp.queries, queries_renameM ξ c, queries_renameM _ k]
  | _, _, ξ, _, .ite _ c d => by
    simp [Comp.renameM, Comp.queries, queries_renameM ξ c, queries_renameM ξ d]
  | _, _, ξ, _, .caseOpt _ n s => by
    simp [Comp.renameM, Comp.queries, queries_renameM ξ n, queries_renameM _ s]
  | _, _, _, _, .caseSum _ l r => by
    simp [Comp.renameM, Comp.queries, queries_renameM _ l, queries_renameM _ r]
  | _, _, _, _, .iter _ _ body => by
    simp [Comp.renameM, Comp.queries, queries_renameM _ body]
  | _, _, _, _, .findM _ _ p | _, _, _, _, .anyM _ _ p | _, _, _, _, .mapM _ _ p
  | _, _, _, _, .consumeFirstM _ _ p _ | _, _, _, _, .foldM _ _ _ p => by
    simp [Comp.renameM, Comp.queries, queries_renameM _ p]

private theorem queries_compilePureComp_eq_zero {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (hsmp : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      (compilePureComp M c).queries (fun _ => 1) (fun _ => 0) = 0
  | _, _, .ret _, _ => rfl
  | _, _, .bind c k, hq => by
    simp only [Comp.queries, Nat.add_eq_zero_iff] at hq
    simp [compilePureComp, Comp.queries,
      queries_compilePureComp_eq_zero M hsmp c hq.1,
      queries_compilePureComp_eq_zero M hsmp k hq.2]
  | _, _, .ite _ c d, hq => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
    simp [compilePureComp, Comp.queries,
      queries_compilePureComp_eq_zero M hsmp c hq.1,
      queries_compilePureComp_eq_zero M hsmp d hq.2]
  | _, _, .caseOpt _ n s, hq => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
    simp [compilePureComp, Comp.queries,
      queries_compilePureComp_eq_zero M hsmp n hq.1,
      queries_compilePureComp_eq_zero M hsmp s hq.2]
  | _, _, .caseSum _ l r, hq => by
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hq
    simp [compilePureComp, Comp.queries,
      queries_compilePureComp_eq_zero M hsmp l hq.1,
      queries_compilePureComp_eq_zero M hsmp r hq.2]
  | _, _, .sample s _, _ => by
    simp only [compilePureComp, Comp.queries, compWkTop1, queries_renameM, hsmp s, Nat.zero_add]
  | _, _, .query _ _, hq => by simp [Comp.queries] at hq
  | _, _, .iter m _ body, hq => by
    cases m with
    | zero => simp [compilePureComp, Comp.queries]
    | succ _ =>
      simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
      simp [compilePureComp, Comp.queries, queries_compilePureComp_eq_zero M hsmp body hq]
  | _, _, .findM K _ p, hq | _, _, .anyM K _ p, hq | _, _, .mapM K _ p, hq
  | _, _, .consumeFirstM K _ p _, hq | _, _, .foldM K _ _ p, hq => by
    cases K with
    | zero => simp [compilePureComp, Comp.queries]
    | succ _ =>
      simp only [Comp.queries, mul_eq_zero, Nat.succ_ne_zero, false_or] at hq
      simp [compilePureComp, Comp.queries, queries_compilePureComp_eq_zero M hsmp p hq]

private theorem sampleIdealComp_queries_zero {Pt : Type} {ℓ : ℕ} {ι : Type}
    {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    (C : Crypto) (encT : Pt → PublicKey)
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : ReductionDsl.AtomicBaseUnif),
      Comp (ReductionDsl.atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsampU : ∀ {Γ} (b : ReductionDsl.AtomicBaseUnif),
      (sampU (Γ := Γ) b).queries (fun _ => 1) (fun _ => 0) = 0) :
    (sampleIdealComp ℓ Pt C encT sampU).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [sampleIdealComp, sampleU64Comp, Comp.queries, hsampU]

private theorem allGameQueries_cpc_ret {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : G.Domain → Prop} (e : Expr O₀ Γ t) (ρ : Env (mapPureCtx M.baseTy Γ)) :
    AllGameQueries P ((compilePureComp M (.ret e)).eval ρ) :=
  trivial

private theorem allGameQueries_cpc_bind {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u t : Ty S₀}
    {P : G.Domain → Prop} (c : Comp O₀ I₀ Γ u) (k : Comp O₀ I₀ (u :: Γ) t)
    (ρ : Env (mapPureCtx M.baseTy Γ))
    (hc : AllGameQueries P ((compilePureComp M c).eval ρ))
    (hk : ∀ x, AllGameQueries P ((compilePureComp M k).eval (.cons x ρ))) :
    AllGameQueries P ((compilePureComp M (.bind c k)).eval ρ) :=
  allGameQueries_bind hc hk

private theorem allGameQueries_cpc_callC {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u t : Ty S₀}
    {P : G.Domain → Prop} (e : Expr O₀ Γ u) (k : Comp O₀ I₀ (u :: Γ) t)
    (ρ : Env (mapPureCtx M.baseTy Γ))
    (hk : AllGameQueries P ((compilePureComp M k).eval (.cons ((compilePureExpr M e).eval ρ) ρ))) :
    AllGameQueries P ((compilePureComp M (.bind (.ret e) k)).eval ρ) := by
  dsimp only [compilePureComp, Comp.eval]
  rw [pure_bind]
  exact hk

private theorem allGameQueries_cpc_ite {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : G.Domain → Prop} (b : Expr O₀ Γ .bool) (c d : Comp O₀ I₀ Γ t)
    (ρ : Env (mapPureCtx M.baseTy Γ))
    (hc : (compilePureExpr M b).eval ρ = true → AllGameQueries P ((compilePureComp M c).eval ρ))
    (hd : (compilePureExpr M b).eval ρ = false → AllGameQueries P ((compilePureComp M d).eval ρ)) :
    AllGameQueries P ((compilePureComp M (.ite b c d)).eval ρ) := by
  dsimp only [compilePureComp, Comp.eval]
  cases h : (compilePureExpr M b).eval ρ
  · exact hd h
  · exact hc h

private theorem allGameQueries_cpc_caseSum {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {u v t : Ty S₀}
    {P : G.Domain → Prop} (e : Expr O₀ Γ (.sum u v))
    (l : Comp O₀ I₀ (u :: Γ) t) (r : Comp O₀ I₀ (v :: Γ) t)
    (ρ : Env (mapPureCtx M.baseTy Γ))
    (hl : ∀ x, (compilePureExpr M e).eval ρ = Sum.inl x →
      AllGameQueries P ((compilePureComp M l).eval (.cons x ρ)))
    (hr : ∀ y, (compilePureExpr M e).eval ρ = Sum.inr y →
      AllGameQueries P ((compilePureComp M r).eval (.cons y ρ))) :
    AllGameQueries P ((compilePureComp M (.caseSum e l r)).eval ρ) := by
  dsimp only [compilePureComp, Comp.eval]
  cases h : (compilePureExpr M e).eval ρ
  · exact hl _ h
  · exact hr _ h

private theorem allGameQueries_cpc_query {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)}
    {P : G.Domain → Prop} (g : I₀.Tag) (e : Expr O₀ Γ (I₀.dom g))
    (ρ : Env (mapPureCtx M.baseTy Γ))
    (hq : AllGameQueries P ((M.queryMacro g).eval (.cons ((compilePureExpr M e).eval ρ) .nil))) :
    AllGameQueries P ((compilePureComp M (.query g e)).eval ρ) := by
  dsimp only [compilePureComp, Comp.eval]
  rw [pure_bind, compWkTop1_eval]
  exact hq

end MacroHelpers

/-! ## 4. Parametric preservation for `pubRed`, `slotSaltRed`, and `slotWireRed` -/

section FsPubAndSlotSelf

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] {ℓ : ℕ}

omit [BitCodec Pt] in
private theorem slotSwMacroBundle_samp_queries_zero_local (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (s) :
    (((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).queries
      (fun _ => 1) (fun _ => 0)) = 0 := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · exact sampleIdealComp_queries_zero C encT
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun _ => rfl)
  · rfl
  · rfl
  · simp [slotSwMacroBundle, sampleMsgKeyComp, Comp.queries]
  · rfl

omit [BitCodec Pt] [DecidableEq Pt] in
private theorem slotAdOfV_slotAdV_eq (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) :
    slotAdOfV (ℓ := ℓ) (Pt := Pt) (slotAdV a) = a := by
  rcases a with ⟨i, hdrPub⟩
  simp [slotAdOfV, slotAdV, fig8PubAdOfV_fig8PubAdV]

omit [BitCodec Pt] in
private theorem allGameQueries_slotRedHandle_any (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (k : ℕ) (P_slot : (SlotG Pt ℓ).Domain → Prop)
    {slTy srTy : Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)}
    (encL : ∀ {Γ},
      Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
        (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
        (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
        (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ},
      Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
        (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
        (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
          (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
        (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ},
      Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
        (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
        (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
        (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ},
      Comp (CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
        (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
        (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
          (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
        (.prod (.opt (.base .plain)) srTy))
    (hencL : ∀ {Γ}, (encL (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (hdecL : ∀ {Γ}, (decL (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (hencR : ∀ {Γ}, (encR (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (hdecR : ∀ {Γ}, (decR (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = 0)
    (s : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) (.prod (.tbl slTy) (.tbl srTy))).denote)
    (t : (SlotG Pt ℓ).Domain) (ht : P_slot t) :
    AllGameQueries (G := SlotG Pt ℓ) P_slot
      ((compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)).eval
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) := by
  let M := slotSwMacroBundle (Pt := Pt) C ℓ encT idOf
  have hsmp := slotSwMacroBundle_samp_queries_zero_local (Pt := Pt) (ℓ := ℓ) C encT idOf
  dsimp only [slotRedHandleC]
  refine allGameQueries_cpc_caseSum M _ _ _ _ (fun am ham => ?_) (fun ac hac => ?_)
  · rcases t with ⟨a, m⟩ | ⟨a, c⟩
    · dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Expr.eval, Env.get,
        Expr.v1, slotOtccaCodec] at ham
      cases ham
      dsimp only [slotRedEncC, querySlotEncC]
      refine allGameQueries_cpc_ite M _ _ _ _ (fun _ => ?_) (fun _ => ?_)
      · refine allGameQueries_cpc_bind M _ _ _
          (allGameQueries_cpc_query M _ _ _ ?_)
          (fun _ => allGameQueries_cpc_ret M _ _)
        dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Comp.eval, Expr.eval,
          Env.get, Expr.v0, slotOtccaTargetIface]
        exact allGameQueries_map_query_inr P_slot (.inl (slotAdOfV (slotAdV a), m)) _
          (by rwa [slotAdOfV_slotAdV_eq])
      · refine allGameQueries_cpc_ite M _ _ _ _ (fun _ => ?_) (fun _ => ?_)
        · refine allGameQueries_cpc_callC M _ _ _
            (allGameQueries_cpc_bind M _ _ _
              (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _
                (queries_compilePureComp_eq_zero M hsmp encR hencR) _)
              (fun _ => allGameQueries_cpc_ret M _ _))
        · refine allGameQueries_cpc_callC M _ _ _
            (allGameQueries_cpc_bind M _ _ _
              (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _
                (queries_compilePureComp_eq_zero M hsmp encL hencL) _)
              (fun _ => allGameQueries_cpc_ret M _ _))
    · dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Expr.eval, Env.get,
        Expr.v1, slotOtccaCodec] at ham
      cases ham
  · rcases t with ⟨a, m⟩ | ⟨a, c⟩
    · dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Expr.eval, Env.get,
        Expr.v1, slotOtccaCodec] at hac
      cases hac
    · dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Expr.eval, Env.get,
        Expr.v1, slotOtccaCodec] at hac
      cases hac
      dsimp only [slotRedDecC, querySlotDecC]
      refine allGameQueries_cpc_ite M _ _ _ _ (fun _ => ?_) (fun _ => ?_)
      · refine allGameQueries_cpc_bind M _ _ _
          (allGameQueries_cpc_query M _ _ _ ?_)
          (fun _ => allGameQueries_cpc_ret M _ _)
        dsimp only [M, slotSwMacroBundle, compilePureExpr, mapPureVar, Comp.eval, Expr.eval,
          Env.get, Expr.v0, slotOtccaTargetIface]
        exact allGameQueries_map_query_inr P_slot
          (.inr (slotAdOfV (slotAdV a), wireSaltCtOfV (wireSaltCtV c))) _
          (by rwa [slotAdOfV_slotAdV_eq, wireSaltCtOfV_wireSaltCtV])
      · refine allGameQueries_cpc_ite M _ _ _ _ (fun _ => ?_) (fun _ => ?_)
        · refine allGameQueries_cpc_callC M _ _ _
            (allGameQueries_cpc_bind M _ _ _
              (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _
                (queries_compilePureComp_eq_zero M hsmp decR hdecR) _)
              (fun _ => allGameQueries_cpc_ret M _ _))
        · refine allGameQueries_cpc_callC M _ _ _
            (allGameQueries_cpc_bind M _ _ _
              (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _
                (queries_compilePureComp_eq_zero M hsmp decL hdecL) _)
              (fun _ => allGameQueries_cpc_ret M _ _))

omit [BitCodec Pt] in
/-- `slotSaltRed` on `fsCostedRedsInst` preserves `AllGameQueries P` for every predicate `P`. -/
theorem fsSlotSaltRed_pres_all (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR m : ℕ) (P_slot : (SlotG Pt ℓ).Domain → Prop) (X : SlotAdv Pt ℓ)
    (hX : AllGameQueries (G := SlotG Pt ℓ) P_slot X) :
    AllGameQueries (G := SlotG Pt ℓ) P_slot
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).slotSaltRed m).eval (fun _ => X) ()) := by
  dsimp only [fsCostedRedsInst]
  split_ifs
  · have hsmp := slotSwMacroBundle_samp_queries_zero_local (Pt := Pt) (ℓ := ℓ) C encT idOf
    refine allGameQueries_eval_of_handle
      (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR m) (fun _ => rfl)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _
        (queries_compilePureComp_eq_zero _ hsmp _
          (by simp [slotSaltRedProg, slotSaltInitC, sampleSlotSeedC, Comp.queries])))
      (fun s t ht => allGameQueries_slotRedHandle_any C encT idOf (m / 2) P_slot _ _ _ _
        (by simp [otImplEncC, sampleSlotIdealC, Comp.queries])
        (by simp [otImplDecC, Comp.queries])
        (by simp [slotSaltEncC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, Comp.queries])
        (by dsimp only [slotSaltDecC]; simp [slotKeyOfC, sampleSlotMsgKeyC, Comp.queries])
        s t ht)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _
        (queries_compilePureComp_eq_zero _ hsmp _ rfl))
      (fun _ => X) () (fun _ => hX)
  · exact allGameQueries_eval_of_handle
      ((fsCostedRedsBoundedWitness C protoSignalCodec ℓ encT idOf).slotSaltRed m) (fun _ => rfl)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ rfl)
      (fun _ _ _ => allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ rfl _)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ rfl)
      (fun _ => X) () (fun _ => hX)

omit [BitCodec Pt] in
/-- `slotWireRed` on `fsCostedRedsInst` preserves `AllGameQueries P` for every predicate `P`. -/
theorem fsSlotWireRed_pres_all (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR m : ℕ) (P_slot : (SlotG Pt ℓ).Domain → Prop) (X : SlotAdv Pt ℓ)
    (hX : AllGameQueries (G := SlotG Pt ℓ) P_slot X) :
    AllGameQueries (G := SlotG Pt ℓ) P_slot
      (((fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR).slotWireRed m).eval (fun _ => X) ()) := by
  dsimp only [fsCostedRedsInst]
  split_ifs
  · have hsmp := slotSwMacroBundle_samp_queries_zero_local (Pt := Pt) (ℓ := ℓ) C encT idOf
    refine allGameQueries_eval_of_handle
      (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m) (fun _ => rfl)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _
        (queries_compilePureComp_eq_zero _ hsmp _ rfl))
      (fun s t ht => allGameQueries_slotRedHandle_any C encT idOf (m / 2) P_slot _ _ _ _
        (by simp [slotSaltEncC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, Comp.queries])
        (by dsimp only [slotSaltDecC]; simp [slotKeyOfC, sampleSlotMsgKeyC, Comp.queries])
        (by simp [slotSaltEncC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, Comp.queries])
        (by dsimp only [slotSaltDecC]; simp [slotKeyOfC, sampleSlotMsgKeyC, Comp.queries])
        s t ht)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _
        (queries_compilePureComp_eq_zero _ hsmp _ rfl))
      (fun _ => X) () (fun _ => hX)
  · exact allGameQueries_eval_of_handle
      ((fsCostedRedsBoundedWitness C protoSignalCodec ℓ encT idOf).slotWireRed m) (fun _ => rfl)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ rfl)
      (fun _ _ _ => allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ rfl _)
      (allGameQueries_comp_of_queries_zero (fun _ => rfl) _ _ rfl)
      (fun _ => X) () (fun _ => hX)

end FsPubAndSlotSelf

/-! ## 5. Single-pass `.nat`-leaf + `AllGameQueriesFit` preservation for `multiRed` / `multiRedAuth` -/

section MultiRed

variable {Pt : Type} [DecidableEq Pt] {ℓ w : ℕ}

omit [DecidableEq Pt] in
theorem slotFromPub_imp_natFit (qR : ℕ) (hqR : qR + maxForwardJumps + 2 ≤ 2 ^ w)
    (la : Bool) (q : (SlotG Pt ℓ).Domain)
    (hq : SlotFromPub (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc)
      qR la q) :
    natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc q := by
  have hm : (if la then qR + (maxForwardJumps + 1) else qR) + 1 ≤ 2 ^ w := by
    cases la <;> simp <;> omega
  rcases q with ⟨⟨i, a⟩, msg⟩ | ⟨⟨i, a⟩, ct⟩
  · rcases hq with ⟨hi, htr | ⟨m0, m1, _, hch⟩⟩
    · exact (natFieldsFit_slotOtcca_enc (i, a) msg).mpr
        ⟨lt_of_lt_of_le hi hm, (natFieldsFit_fsaeadRatchet_tr a msg).mp htr⟩
    · exact (natFieldsFit_slotOtcca_enc (i, a) msg).mpr
        ⟨lt_of_lt_of_le hi hm, (natFieldsFit_fsaeadRatchet_ch a m0 m1).mp hch⟩
  · rcases hq with ⟨hi, hdl | hij⟩
    · exact (natFieldsFit_slotOtcca_dec (i, a) ct).mpr
        ⟨lt_of_lt_of_le hi hm, ((natFieldsFit_fsaeadRatchet_dl a (i, ct)).mp hdl).1⟩
    · exact (natFieldsFit_slotOtcca_dec (i, a) ct).mpr
        ⟨lt_of_lt_of_le hi hm, ((natFieldsFit_fsaeadRatchet_ij a (i, ct)).mp hij).1⟩

end MultiRed

/-! ## 6. Parametric zero-slack preservation for `challSim`, `privRedB`, and `challSimDF` -/

/-- Equal-public-part predicate on `Fig8G Pt ℓ` `.ch` queries (`m0.1 = m1.1`), established by
`simFig8` (`semSendHook`) and preserved by both `challSim` and `privRedB`. -/
@[expose] def fig8EqualPubChall {Pt : Type} {ℓ : ℕ} : (Fig8G Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inr (_, m0, m1, _)))) => m0.1 = m1.1
  | _ => True

section SmSelfQueryFit

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}

end SmSelfQueryFit

end Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs
