/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5KyberKgDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5RejKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesExt
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Common.RflKernel
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve
import ProofLib.Core.V4.Tactics.Call
import ProofLib.Arm64.V4.Arm64WpSteps

/-!
# ProofLib V5 Verification of `kyber_generate_keypair` Phase 1 (`b0..b152` + `b3` → `b153`)

Verifies Prologue + `G(seed[0..32))` + SampleNTT `4 × 4` matrix `A` for
`GeneratedLean.VDec.MlKemV5KyberKgDecomp.mlkemV5KyberKg_l1` under `keptAllocaPlan 25440`:
- **Phase 1A (`b0..b2 → b4`)**: Stack probing and uninit-alloca materialization under
  `keptAllocaPlan 25440`, `G(seed[0..32)) = rho ‖ sigma` via `keccak2<72, 0x06>`,
  header slot setup (`rho`, `rhoPtr`, `seedPtr`, `outPtr`, `tHatPtr`, `sigma`), and
  `.rodata` / `rho`-lane spills.
- **Phase 1B (`b4..b152` + latch `b3` → `b153`)**: Outer 4-column SampleNTT loop computing
  all 16 polynomials of `A = sampleMatrixWith sampleNtt 4 rho true` into
  `stack[10704..18896)` (`0x29d0..0x49d0`), with all call-free Keccak-f1600 permutations
  (`b5..b33`, `b88..b100`), rejection-sampling ladders (`b42..b80`, `b101..b139`), clamps,
  and compaction (`b144..b148`) verified in pure Tier-1 `BufReaches` and lifted via
  `arm64WpPromotedBlock_of_bufReaches`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5Sample

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsToUninit)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.MLKEM (
  Poly Poly16 sampleMatrixWith sampleNtt zeroPoly mlkemQ Kyber1024KeyGenTerminates
  parseRej12Candidates shake128FirstBlocks
)
open CryptoGames.SHA3 (
  sha3_512List KeccakState keccakF1600 keccakF1600Round keccakRoundConstants
  keccakExtractRate keccakAbsorb keccakPermuteN
)
open LibsignalBinary.Generated.Crypto (
  cst16_off2910Atom cst16_off2920Atom cst16_off2930Atom cst16_off2940Atom cst16_off2950Atom
)
open GeneratedLean.VDec.MlKemV5KyberKgDecomp (mlkemV5KyberKg_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  evalMlKemRaw evalMlKemRaw_sound SymVal SymBuf SymBufsMatch keptAllocaPlan
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  Mat4Represents
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (poly32Bytes)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)

public section

/-! ## 1. External Callee Contracts, Exit Args, Exit Stack Invariant, & Plan Validity -/

/-- External `memset` contract at `(sym := 0, ccId := 1)` accepting `|==> ptsToUninit dst n`
    for zero-fills up to `10240` bytes (`712`, `1536`, `2176`, `10240`). -/
@[expose] def KyberKgSampleMemsetOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (n : Nat), n ≤ 10240 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 0 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + n ≤ 2 ^ 64 →
        (|==> ptsToUninit dst n) ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)] rets ⊢
          ptsTo dst .full (List.replicate n 0#8) ∗ ⌜rets.length = 1⌝)

/-- External `memcpy` contract at `(sym := 1, ccId := 1)` accepting `|==> ptsToUninit dst n`
    for copies up to `2048` bytes (`512`, `520`, `2048`). -/
@[expose] def KyberKgSampleMemcpyOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (n : Nat) (srcBs : List (BitVec 8)),
    n ≤ 2048 → srcBs.length = n →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + n ≤ 2 ^ 64 → src.toNat + n ≤ 2 ^ 64 →
        ((|==> ptsToUninit dst n) ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rets.length = 1⌝)

/-- External `keccak2<72, 0x06>` (`SHA3-512`) contract at `(sym := 2, ccId := 1)` for a
    duplicated 32-byte slice pair `[(&seed, 32), (&seed, 32)]` with fractional read ownership
    `dq` on `seed` and two 64-byte output buffers (`out0` via `|==>`, `out1` uninit). -/
@[expose] def KyberKgSampleKeccak72Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)),
    msg.length = 32 → p.toNat + 32 ≤ 2 ^ 64 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 2 1 spec ∧
      (∀ desc out0 out1 : BitVec 64,
        (ptsTo desc .full (keccakSlicePairBytes p 32 p 32) ∗
         ptsTo p dq msg ∗
         (|==> ptsToUninit out0 64) ∗
         ptsToUninit out1 64) ⊢
          spec.pre [.int .w64 desc, .int .w64 out0, .int .w64 out1]) ∧
      (∀ desc out0 out1 : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 desc, .int .w64 out0, .int .w64 out1] rets ⊢
          ptsTo desc .full (keccakSlicePairBytes p 32 p 32) ∗
          ptsTo p dq msg ∗
          ptsTo out0 .full (sha3_512List msg) ∗
          ptsTo out1 .full (sha3_512List msg) ∗
          ⌜rets.length = 1⌝)

/-- Exact 3 entry arguments `[x24, x25, x29]` passed from latch `b3` into `b153`. -/
@[expose] def b153Args (ab0 : BitVec 64) : List Val :=
  [.int .w64 (ab0 + 25040#64), .int .w64 (ab0 + 23504#64), .int .w64 (ab0 + 25504#64)]

/-- Stack-frame invariant on `alloca 0` (`25440` B at `ab 0`) upon entering `b153`,
    matching downstream `KyberKgV5NoiseS` (`sigma` at `[20976..21008)`) and
    `KyberKgV5DotSer.kyberKgV5_dotSer_ok`. -/
structure KyberKgSampleExitStack
    (ab0 seedPtr outPtr : BitVec 64)
    (seed : List.Vector (BitVec 8) 64)
    (aMat16 : Fin 4 → Fin 4 → Poly16)
    (stack : List (BitVec 8)) : Prop where
  len : stack.length = 25440
  rhoHi : (stack.drop 0).take 16 = ((sha3_512List (seed.toList.take 32)).take 32).drop 16
  rhoLo : (stack.drop 16).take 16 = ((sha3_512List (seed.toList.take 32)).take 32).take 16
  rhoPtr : (stack.drop 32).take 8 = Val.encodeLE .w64 (.int .w64 (ab0 + 20944#64))
  seedPtr_eq : (stack.drop 40).take 8 = Val.encodeLE .w64 (.int .w64 seedPtr)
  outPtr_eq : (stack.drop 48).take 8 = Val.encodeLE .w64 (.int .w64 outPtr)
  tHatPtr : (stack.drop 56).take 8 = Val.encodeLE .w64 (.int .w64 (ab0 + 18896#64))
  aMat_eq : ∀ r c : Fin 4,
    (stack.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 =
      poly32Bytes (PolyVec128 (aMat16 r c))
  aMat_rep : Mat4Represents aMat16
    (sampleMatrixWith sampleNtt 4 ((sha3_512List (seed.toList.take 32)).take 32) true)
  zero20944 : (stack.drop 20944).take 32 = List.replicate 32 0#8
  sigma_eq : (stack.drop 20976).take 32 = (sha3_512List (seed.toList.take 32)).drop 32

/-- Read-only `.rodata` atoms accessed in `kyber_generate_keypair` Phase 1 (`b2` & Keccak rounds). -/
@[expose] def KyberKgSampleRoCtx (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 3) .discarded cst16_off2910Atom.bytes ∗
  ptsTo (envCtx.symAddr 4) .discarded keccakRcAtom.bytes ∗
  ptsTo (envCtx.symAddr 5) .discarded cst16_off2920Atom.bytes ∗
  ptsTo (envCtx.symAddr 6) .discarded cst16_off2930Atom.bytes ∗
  ptsTo (envCtx.symAddr 7) .discarded cst16_off2950Atom.bytes ∗
  ptsTo (envCtx.symAddr 8) .discarded cst16_off2940Atom.bytes

/-- O(1) `checkMem2Reg` certificate for `keptAllocaPlan 25440` on `mlkemV5KyberKg_l1`. -/
theorem checkMem2Reg_kyberKg_sample :
    checkMem2Reg mlkemV5KyberKg_l1 (keptAllocaPlan 25440) = true := by
  have hAllocas : mlkemV5KyberKg_l1.allocas = [{ size := 25440, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan,
    hAllocas, List.isEmpty_nil, ↓reduceIte, Bool.and_true, List.all_nil, List.zipIdx_nil]
  decide

end


/-! ## 2. Shared `MlKemV5SymEngine` Adapter, Rodata Context, Path Engine, & Call Helpers -/

open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine (
  ExtVal ExtBuf ExtBufsMatch ExtCfg ExtEnvMatches extEnvAllExact extEnvGet
  lookupSlot allDisjoint stepExtOpsFast stepExtBr stepExtCondBr
  symMapOfBase allocaMapOfBase
)

private abbrev kgDisjointRange := MlKemV5BufSim.disjointRange

private def kgBlk (i : Nat) : V4Block :=
  mlkemV5KyberKg_l1.blocks[i]?.getD ⟨[], [], .unreachable⟩

private theorem kgBlk_getElem? (i : Nat) (h : (mlkemV5KyberKg_l1.blocks[i]?).isSome = true) :
    mlkemV5KyberKg_l1.blocks[i]? = some (kgBlk i) := by
  cases hEq : mlkemV5KyberKg_l1.blocks[i]? with
  | none => simp [hEq] at h
  | some b => simp [kgBlk, hEq]

private theorem arm64WpPromotedBlock_of_wpBlockTerm_kept25440
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {P : SepProp}
    (h : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5KyberKg_l1 ab
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5KyberKg_l1.allocas ab ∗ post rets))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5KyberKg_l1.allocas ab ∗ tailPost rets))
      (fun o _ => onExit o) blkId args) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1
      (keptAllocaPlan 25440) post tailPost blkId args [] :=
  MlKemV5SymEngine.arm64WpPromotedBlock_kept_intro (hAlloca := rfl) (by decide) h

private theorem wpBlockTerm_of_arm64WpPromotedBlock_kept25440
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {P : SepProp}
    (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (h : P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1
      (keptAllocaPlan 25440) post tailPost blkId args []) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg mlkemV5KyberKg_l1 ab
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5KyberKg_l1.allocas ab ∗ post rets))
      (fun rets => |==> (boundedAllocas arm64V4Arch.logic mlkemV5KyberKg_l1.allocas ab ∗ tailPost rets))
      (fun o _ => onExit o) blkId args :=
  MlKemV5SymEngine.arm64WpPromotedBlock_kept_elim (hAlloca := rfl) (by decide) hBase h

private theorem wpBlockTerm_enter_arm64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {fn : V4Fn} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {blk : V4Block} {args : List Val} {P : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hOps : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
        (fun nb nvs => wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost
          (fun o _ => onExit o) nb nvs)
        post tailPost blk.term env')) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost (fun o _ => onExit o) blkId args := by
  refine AtomSep.Entails.trans ?_
    (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost (fun o _ => onExit o) blkId args)
  simpa [wpBlockStep, hBlk] using hOps

private theorem arm64_wpOps_append
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (ops1 ops2 : List Op) (env : List Val) (k : List Val → SepProp) :
    wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (ops1 ++ ops2) env k =
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ops1 env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ops2 env' k) :=
  ProofLib.V4.wpOps_append arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) ops1 ops2 env k

private def kgSymMapBase : SymId → Option ExtVal
  | 3 => some (.ptr 1 0)
  | 4 => some (.ptr 2 0)
  | 5 => some (.ptr 3 0)
  | 6 => some (.ptr 4 0)
  | 7 => some (.ptr 5 0)
  | 8 => some (.ptr 6 0)
  | _ => none

private def kgSymMap : SymId → Int → Option ExtVal := symMapOfBase kgSymMapBase

private def kgAllocaMapBase : AllocaId → Option ExtVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def kgAllocaMap : AllocaId → Int → Option ExtVal := allocaMapOfBase kgAllocaMapBase

private def kgBasesFn (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) : Nat → BitVec 64
  | 0 => ab0
  | 1 => envCtx.symAddr 3
  | 2 => envCtx.symAddr 4
  | 3 => envCtx.symAddr 5
  | 4 => envCtx.symAddr 6
  | 5 => envCtx.symAddr 7
  | 6 => envCtx.symAddr 8
  | _ => 0#64

private theorem kgSymMap_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) :
    ∀ s addend ev, kgSymMap s addend = some ev →
      ev.Matches (kgBasesFn ab0 envCtx) (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 addend)) :=
  MlKemV5SymEngine.symMapOfBase_sound fun s ev h => by
    unfold kgSymMapBase at h; split at h <;> cases h <;> simp [ExtVal.Matches, kgBasesFn]

private theorem kgAllocaMap_ok (ab : AllocaId → BitVec 64) (envCtx : Arm64EnvCtx) :
    ∀ slot off ev, kgAllocaMap slot off = some ev →
      ev.Matches (kgBasesFn (ab 0) envCtx) (.int .w64 (ab slot + BitVec.ofInt 64 off)) :=
  MlKemV5SymEngine.allocaMapOfBase_sound fun slot ev h => by
    unfold kgAllocaMapBase at h; (split at h <;> cases h); simp [ExtVal.Matches, kgBasesFn]

private def kgRoExtBufs (envCtx : Arm64EnvCtx) : List ExtBuf :=
  [ { base := envCtx.symAddr 3, len := 16, dq := .discarded, constBytes := some cst16_off2910Atom.bytes, readConst := true },
    { base := envCtx.symAddr 4, len := 192, dq := .discarded, constBytes := some keccakRcAtom.bytes, readConst := true },
    { base := envCtx.symAddr 5, len := 16, dq := .discarded, constBytes := some cst16_off2920Atom.bytes, readConst := true },
    { base := envCtx.symAddr 6, len := 16, dq := .discarded, constBytes := some cst16_off2930Atom.bytes, readConst := true },
    { base := envCtx.symAddr 7, len := 16, dq := .discarded, constBytes := some cst16_off2950Atom.bytes, readConst := true },
    { base := envCtx.symAddr 8, len := 16, dq := .discarded, constBytes := some cst16_off2940Atom.bytes, readConst := true } ]

private def kgRoBufCells (envCtx : Arm64EnvCtx) : BufMem :=
  [ .init (envCtx.symAddr 3) .discarded cst16_off2910Atom.bytes,
    .init (envCtx.symAddr 4) .discarded keccakRcAtom.bytes,
    .init (envCtx.symAddr 5) .discarded cst16_off2920Atom.bytes,
    .init (envCtx.symAddr 6) .discarded cst16_off2930Atom.bytes,
    .init (envCtx.symAddr 7) .discarded cst16_off2950Atom.bytes,
    .init (envCtx.symAddr 8) .discarded cst16_off2940Atom.bytes ]

private theorem kgExtBufsMatch_with_ro (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (eb0 : ExtBuf) (c0 : BufCell) (h0 : eb0.Matches (kgBasesFn ab0 envCtx) c0) :
    ExtBufsMatch (kgBasesFn ab0 envCtx) (eb0 :: kgRoExtBufs envCtx) (c0 :: kgRoBufCells envCtx) := by
  have h1 := ExtBuf.Matches.init_constBytes (bases := kgBasesFn ab0 envCtx) (base := envCtx.symAddr 3)
    (dq := .discarded) (bs := cst16_off2910Atom.bytes) (by decide) true
  have h2 := ExtBuf.Matches.init_constBytes (bases := kgBasesFn ab0 envCtx) (base := envCtx.symAddr 4)
    (dq := .discarded) (bs := keccakRcAtom.bytes) (by rw [Ntt1024Rodata.keccakRcAtom_bytes_len]; decide) true
  have h3 := ExtBuf.Matches.init_constBytes (bases := kgBasesFn ab0 envCtx) (base := envCtx.symAddr 5)
    (dq := .discarded) (bs := cst16_off2920Atom.bytes) (by decide) true
  have h4 := ExtBuf.Matches.init_constBytes (bases := kgBasesFn ab0 envCtx) (base := envCtx.symAddr 6)
    (dq := .discarded) (bs := cst16_off2930Atom.bytes) (by decide) true
  have h5 := ExtBuf.Matches.init_constBytes (bases := kgBasesFn ab0 envCtx) (base := envCtx.symAddr 7)
    (dq := .discarded) (bs := cst16_off2950Atom.bytes) (by decide) true
  have h6 := ExtBuf.Matches.init_constBytes (bases := kgBasesFn ab0 envCtx) (base := envCtx.symAddr 8)
    (dq := .discarded) (bs := cst16_off2940Atom.bytes) (by decide) true
  simp only [show cst16_off2910Atom.bytes.length = 16 from rfl, Ntt1024Rodata.keccakRcAtom_bytes_len,
    show cst16_off2920Atom.bytes.length = 16 from rfl, show cst16_off2930Atom.bytes.length = 16 from rfl,
    show cst16_off2950Atom.bytes.length = 16 from rfl, show cst16_off2940Atom.bytes.length = 16 from rfl] at h1 h2 h3 h4 h5 h6
  exact MlKemV5SymEngine.extBufsMatch_cons h0
    (MlKemV5SymEngine.extBufsMatch_cons h1
    (MlKemV5SymEngine.extBufsMatch_cons h2
    (MlKemV5SymEngine.extBufsMatch_cons h3
    (MlKemV5SymEngine.extBufsMatch_cons h4
    (MlKemV5SymEngine.extBufsMatch_cons h5
    (MlKemV5SymEngine.extBufsMatch_cons h6 (MlKemV5SymEngine.extBufsMatch_nil _)))))))

private theorem kgExtBufsMatch_ro_tail {ab0 : BitVec 64} {envCtx : Arm64EnvCtx}
    {eb0 : ExtBuf} {m : BufMem} (hBase0 : eb0.base = ab0) (hDq0 : eb0.dq = .full)
    (hM : ExtBufsMatch (kgBasesFn ab0 envCtx) (eb0 :: kgRoExtBufs envCtx) m) :
    ∃ stack', m = BufCell.init ab0 .full stack' :: kgRoBufCells envCtx ∧
      eb0.Matches (kgBasesFn ab0 envCtx) (.init ab0 .full stack') := by
  have hRoCell : ∀ (b : BitVec 64) (len : Nat) (bs : List (BitVec 8)) (c : BufCell),
      ({ base := b, len := len, dq := .discarded, constBytes := some bs, readConst := true } : ExtBuf).Matches
        (kgBasesFn ab0 envCtx) c → bs.length = len → c = .init b .discarded bs := by
    intro b len bs c hC hL
    rcases hC with ⟨bs', rfl, hL', _, hCb, _, _⟩
    have hEq := hCb bs 0 len rfl rfl
    dsimp only at hL'
    have hTake1 : (bs'.drop 0).take len = bs' := by simp [List.take_of_length_le (by omega : bs'.length ≤ len)]
    have hTake2 : (bs.drop 0).take len = bs := by simp [List.take_of_length_le (by omega : bs.length ≤ len)]
    rw [hTake1, hTake2] at hEq; subst hEq; rfl
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hM with ⟨c0, m1, rfl, hM0, hT1⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hT1 with ⟨c1, m2, rfl, hM1, hT2⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hT2 with ⟨c2, m3, rfl, hM2, hT3⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hT3 with ⟨c3, m4, rfl, hM3, hT4⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hT4 with ⟨c4, m5, rfl, hM4, hT5⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hT5 with ⟨c5, m6, rfl, hM5, hT6⟩
  rcases MlKemV5SymEngine.extBufsMatch_cons_elim hT6 with ⟨c6, m7, rfl, hM6, hT7⟩
  have hNil := MlKemV5SymEngine.extBufsMatch_nil_elim hT7; subst hNil
  have e1 := hRoCell _ _ _ _ hM1 rfl
  have e2 := hRoCell _ _ _ _ hM2 Ntt1024Rodata.keccakRcAtom_bytes_len
  have e3 := hRoCell _ _ _ _ hM3 rfl
  have e4 := hRoCell _ _ _ _ hM4 rfl
  have e5 := hRoCell _ _ _ _ hM5 rfl
  have e6 := hRoCell _ _ _ _ hM6 rfl
  subst e1 e2 e3 e4 e5 e6
  rcases hM0 with ⟨stack', rfl, hL0, hB0, hCb0, hCh0, hSl0⟩
  exact ⟨stack', by simp [kgRoBufCells, hBase0, hDq0], ⟨stack', by simp [hBase0, hDq0], hL0, hB0, hCb0, hCh0, hSl0⟩⟩

private theorem kgBasesFn_agree_with_ro (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (eb0 : ExtBuf)
    (h0 : eb0.base = ab0) :
    ∀ i eb, (eb0 :: kgRoExtBufs envCtx)[i]? = some eb → eb.base = kgBasesFn ab0 envCtx i := by
  intro i eb hGet
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [kgRoExtBufs] at hGet <;>
    (subst hGet; simp [kgBasesFn, h0])

private theorem interpBufMem_with_ro (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (stack : List (BitVec 8)) :
    (ptsTo ab0 .full stack ∗ KyberKgSampleRoCtx envCtx) ⊢
      interpBufMem arm64V4Arch.logic (.init ab0 .full stack :: kgRoBufCells envCtx) := by
  simp only [interpBufMem, interpBufCell, kgRoBufCells, KyberKgSampleRoCtx,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp, arm64V4Arch_logic_ptsTo]
  sep_perm

private theorem interpBufMem_with_ro_inv (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (stack : List (BitVec 8)) :
    interpBufMem arm64V4Arch.logic (.init ab0 .full stack :: kgRoBufCells envCtx) ⊢
      (ptsTo ab0 .full stack ∗ KyberKgSampleRoCtx envCtx) := by
  simp only [interpBufMem, interpBufCell, kgRoBufCells, KyberKgSampleRoCtx,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_emp, arm64V4Arch_logic_ptsTo]
  sep_perm

private theorem lift_bufReaches_to_kept25440
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {b : BlockId} {vs : List Val} {stack : List (BitVec 8)}
    {Stop : StepOutcome → BufMem → Prop}
    (hReach : BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      Stop b vs [] (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost nb nvs nrs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberKg_l1.allocas (keptAllocaPlan 25440) ab ∗ post vals)) :
    (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost b vs [] := by
  refine AtomSep.Entails.trans (by sep_perm :
    (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
    (ptsTo (ab 0) .full stack ∗ KyberKgSampleRoCtx envCtx) ∗ F) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (interpBufMem_with_ro (ab 0) envCtx stack)) ?_
  exact MlKemV5SymEngine.arm64WpPromotedBlock_kept_of_bufReaches checkMem2Reg_kyberKg_sample hReach hJump hRet

/-! ### 2B. Slot Invariants (`SpillsMatch`, `Cache8Match`), Boxed Clobber Check, & Unified Path Engine -/

private def SpillsMatch (stack : List (BitVec 8)) (spills : List (Nat × BitVec 128)) : Prop :=
  ∀ p ∈ spills, p.1 + 16 ≤ 25440 ∧ (stack.drop p.1).take 16 = Val.encodeLE .w128 (.v128 p.2)

private def Cache8Match (bases : Nat → BitVec 64) (stack : List (BitVec 8)) (c8 : List (Nat × ExtVal)) : Prop :=
  ∀ p ∈ c8, p.1 + 8 ≤ 25440 ∧ MlKemV5SymEngine.extValMatchesWidth .w64 p.2 = true ∧
    (stack.drop p.1).take 8 = Val.encodeLE .w64 (p.2.eval bases)

private theorem spillsMatch_nil (stack : List (BitVec 8)) : SpillsMatch stack [] := fun _ h => nomatch h
private theorem cache8Match_nil (bases : Nat → BitVec 64) (stack : List (BitVec 8)) : Cache8Match bases stack [] := fun _ h => nomatch h

private theorem spillsMatch_append {stack : List (BitVec 8)} {s1 s2 : List (Nat × BitVec 128)}
    (h1 : SpillsMatch stack s1) (h2 : SpillsMatch stack s2) : SpillsMatch stack (s1 ++ s2) :=
  fun p hp => (List.mem_append.mp hp).elim (h1 p) (h2 p)

private theorem spillsMatch_append_elim {stack : List (BitVec 8)} {l1 l2 : List (Nat × BitVec 128)}
    (h : SpillsMatch stack (l1 ++ l2)) : SpillsMatch stack l1 ∧ SpillsMatch stack l2 :=
  ⟨fun p hp => h p (List.mem_append_left _ hp), fun p hp => h p (List.mem_append_right _ hp)⟩

private theorem cache8Match_append_elim {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {l1 l2 : List (Nat × ExtVal)} (h : Cache8Match bases stack (l1 ++ l2)) :
    Cache8Match bases stack l1 ∧ Cache8Match bases stack l2 :=
  ⟨fun p hp => h p (List.mem_append_left _ hp), fun p hp => h p (List.mem_append_right _ hp)⟩

private theorem spillsMatch_of_subset {stack : List (BitVec 8)} {s1 s2 : List (Nat × BitVec 128)}
    (hSub : ∀ p ∈ s2, p ∈ s1) (h1 : SpillsMatch stack s1) : SpillsMatch stack s2 :=
  fun p hp => h1 p (hSub p hp)

private theorem spillsMatch_preserved {stack stack' : List (BitVec 8)} {wr : List (Nat × Nat)}
    {spills : List (Nat × BitVec 128)}
    (hPres : ∀ lo n, allDisjoint wr lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n)
    (hDisj : ∀ p ∈ spills, allDisjoint wr p.1 16 = true)
    (hSp : SpillsMatch stack spills) : SpillsMatch stack' spills := fun p hp =>
  let ⟨hF, hSl⟩ := hSp p hp
  ⟨hF, (hPres p.1 16 (hDisj p hp)).trans hSl⟩

private def clobInBoxes (clob boxes : List (Nat × Nat)) : Bool :=
  clob.all fun p => boxes.any fun b => Nat.ble b.1 p.1 && Nat.ble (p.1 + p.2) (b.1 + b.2)

private theorem allDisjoint_of_clobInBoxes {clob boxes : List (Nat × Nat)} {lo n : Nat}
    (hIn : clobInBoxes clob boxes = true) (hBox : allDisjoint boxes lo n = true) :
    allDisjoint clob lo n = true := by
  simp only [allDisjoint, List.all_eq_true, MlKemV5SymEngine.disjointRange_iff] at hBox ⊢
  intro p hp
  have hP := List.all_eq_true.mp hIn p hp
  rcases List.any_eq_true.mp hP with ⟨b, hbMem, hbSub⟩
  simp only [Bool.and_eq_true, Nat.ble_eq] at hbSub
  have hD := hBox b hbMem
  omega

private theorem stack_eq_of_wr_nil {st st' : List (BitVec 8)}
    (hL : st.length = 25440) (hL' : st'.length = 25440)
    (hP : ∀ lo n, allDisjoint [] lo n = true → (st'.drop lo).take n = (st.drop lo).take n) :
    st' = st := by
  have h := hP 0 25440 rfl
  simpa [List.drop_zero, List.take_of_length_le (by omega : st'.length ≤ 25440),
         List.take_of_length_le (by omega : st.length ≤ 25440)] using h

private def mkKgExtBuf (ab0 : BitVec 64) (inCh16 : Option (Nat → BitVec 128))
    (inC16 : List (Nat × BitVec 128)) (inC8 : List (Nat × ExtVal)) (stack : List (BitVec 8)) : ExtBuf :=
  { base := ab0, len := 25440, dq := .full, constBytes := some stack, readConst := false,
    chunk16 := inCh16,
    slots := inC16.map (fun p => (p.1, .w128, .val (.v128 p.2))) ++ inC8.map (fun p => (p.1, .w64, p.2)),
    clobbered := [] }

private theorem mkKgExtBufs_matches (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (inCh16 : Option (Nat → BitVec 128)) (inC16 : List (Nat × BitVec 128)) (inC8 : List (Nat × ExtVal))
    {stack : List (BitVec 8)} (hLen : stack.length = 25440)
    (hCh : ∀ f k, inCh16 = some f → 16 * k + 16 ≤ 25440 →
      (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k)))
    (h16 : SpillsMatch stack inC16) (h8 : Cache8Match (kgBasesFn ab0 envCtx) stack inC8) :
    ExtBufsMatch (kgBasesFn ab0 envCtx)
      (mkKgExtBuf ab0 inCh16 inC16 inC8 stack :: kgRoExtBufs envCtx)
      (BufCell.init ab0 .full stack :: kgRoBufCells envCtx) := by
  refine kgExtBufsMatch_with_ro ab0 envCtx _ _ ?_
  refine ⟨stack, rfl, hLen, show (25440 : Nat) ≤ 2 ^ 64 by decide, (fun cb _ _ h _ => by cases h; rfl),
    (fun f k hChEq hFit _ => hCh f k hChEq hFit), fun off w ev hMem => ?_⟩
  rcases List.mem_append.mp hMem with hM16 | hM8
  · rcases List.mem_map.mp hM16 with ⟨p, hp, hEq⟩
    cases hEq
    have ⟨hF, hSl⟩ := h16 p hp
    refine ⟨hF, ?_⟩
    simp only [ExtVal.Matches, hSl]
    exact Val.decodeLE_encodeLE .w128 rfl
  · rcases List.mem_map.mp hM8 with ⟨p, hp, hEq⟩
    cases hEq
    have ⟨hF, hW, hSl⟩ := h8 p hp
    refine ⟨hF, ?_⟩
    rcases p with ⟨off', ev'⟩; dsimp only at hF hW hSl ⊢
    cases ev' with
    | val v =>
        cases v with
        | int iw bv =>
            cases iw <;> simp [MlKemV5SymEngine.extValMatchesWidth] at hW
            rw [hSl, Val.decodeLE_encodeLE .w64 rfl]; rfl
        | _ => simp [MlKemV5SymEngine.extValMatchesWidth] at hW
    | ptr i o =>
        cases o <;> (rw [hSl, Val.decodeLE_encodeLE .w64 rfl]; exact ExtVal.matches_of_exact rfl)
    | ptrPage i o => rw [hSl, Val.decodeLE_encodeLE .w64 rfl]; exact ExtVal.matches_of_exact rfl
    | ptrPageOff i o => rw [hSl, Val.decodeLE_encodeLE .w64 rfl]; exact ExtVal.matches_of_exact rfl
    | any => simp [MlKemV5SymEngine.extValMatchesWidth] at hW

private theorem spillsMatch_of_lookupSlot_eq {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {eb0' : ExtBuf} {stack' : List (BitVec 8)} {outC16 : List (Nat × BitVec 128)}
    (hM0 : eb0'.Matches bases (.init ab0 .full stack')) (hLen' : stack'.length = 25440)
    (hLkEq : outC16.map (fun p => lookupSlot p.1 .w128 eb0'.slots) =
      outC16.map (fun p => some (.val (.v128 p.2)))) :
    SpillsMatch stack' outC16 := by
  have hAux : ∀ l : List (Nat × BitVec 128),
      l.map (fun p => lookupSlot p.1 .w128 eb0'.slots) = l.map (fun p => some (.val (.v128 p.2))) →
      ∀ p ∈ l, lookupSlot p.1 .w128 eb0'.slots = some (.val (.v128 p.2)) := by
    intro l hl; induction l with
    | nil => intro _ hp; cases hp
    | cons hd tl ih =>
        simp only [List.map_cons, List.cons.injEq] at hl
        intro p hp; cases hp with | head => exact hl.1 | tail _ htl => exact ih hl.2 p htl
  intro p hp
  have ⟨hF, hSl⟩ := hM0.get_slot128 (hAux outC16 hLkEq p hp)
  exact ⟨hLen' ▸ hF, hSl⟩

private theorem cache8Match_of_lookupSlot_eq {bases : Nat → BitVec 64} {ab0 : BitVec 64}
    {eb0' : ExtBuf} {stack' : List (BitVec 8)} {outC8 : List (Nat × ExtVal)}
    (hM0 : eb0'.Matches bases (.init ab0 .full stack')) (hLen' : stack'.length = 25440)
    (hW64 : outC8.all (fun p => MlKemV5SymEngine.extValMatchesWidth .w64 p.2) = true)
    (hLkEq : outC8.map (fun p => lookupSlot p.1 .w64 eb0'.slots) = outC8.map (fun p => some p.2)) :
    Cache8Match bases stack' outC8 := by
  have hAux : ∀ l : List (Nat × ExtVal),
      l.map (fun p => lookupSlot p.1 .w64 eb0'.slots) = l.map (fun p => some p.2) →
      ∀ p ∈ l, lookupSlot p.1 .w64 eb0'.slots = some p.2 := by
    intro l hl; induction l with
    | nil => intro _ hp; cases hp
    | cons hd tl ih =>
        simp only [List.map_cons, List.cons.injEq] at hl
        intro p hp; cases hp with | head => exact hl.1 | tail _ htl => exact ih hl.2 p htl
  intro p hp
  have hW := List.all_eq_true.mp hW64 p hp
  have hEx : MlKemV5SymEngine.extValIsExact p.2 = true := by
    rcases p with ⟨_, ev'⟩; cases ev' <;> simp [MlKemV5SymEngine.extValMatchesWidth] at hW <;> rfl
  have ⟨hF, hDecM⟩ := hM0.get_slot (hAux outC8 hLkEq p hp)
  have hDecEq := ExtVal.eq_eval_of_matches hEx hDecM
  have hF8 : p.1 + 8 ≤ stack'.length := hF
  have hSlLen : ((stack'.drop p.1).take 8).length = 8 := by simp; omega
  exact ⟨hLen' ▸ hF8, hW, (Val.encodeLE_decodeLE .w64 hSlLen).symm.trans (congrArg (Val.encodeLE .w64) hDecEq)⟩

private def kgExtCfg : ExtCfg := { align0 := true, allowAny := false }
private def kgExtCfgAny : ExtCfg := { align0 := true, allowAny := true }

private theorem strictExtList_id {α β : Type} : ∀ (l : List α) (k : List α → β), MlKemV5SymEngine.strictExtList l k = k l
  | [], _ => rfl
  | x :: xs, k => strictExtList_id xs (fun xs' => k (x :: xs'))

private theorem strictExtVal_id {β : Type} (ev : ExtVal) (k : ExtVal → β) : MlKemV5SymEngine.strictExtVal ev k = k ev := by
  cases ev <;> rfl

private theorem strictExtValList_id {β : Type} : ∀ (l : List ExtVal) (k : List ExtVal → β), MlKemV5SymEngine.strictExtValList l k = k l
  | [], _ => rfl
  | x :: xs, k => by simp only [MlKemV5SymEngine.strictExtValList, strictExtVal_id, strictExtValList_id]

private theorem strictExtBuf_id {β : Type} (eb : ExtBuf) (k : ExtBuf → β) : MlKemV5SymEngine.strictExtBuf eb k = k eb := by
  cases eb; simp only [MlKemV5SymEngine.strictExtBuf, strictExtList_id]

private theorem strictExtBufs_id {β : Type} : ∀ (l : List ExtBuf) (k : List ExtBuf → β), MlKemV5SymEngine.strictExtBufs l k = k l
  | [], _ => rfl
  | eb :: rest, k => by simp only [MlKemV5SymEngine.strictExtBufs, strictExtBuf_id, strictExtBufs_id]

private def stepKgExtOp (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (op : Op) (senv : List ExtVal) (ebufs : List ExtBuf) : Option (List ExtVal × List ExtBuf) :=
  match op with
  | .isaRaw id [v1, v2] =>
      if Nat.beq id 835 && Nat.beq v1 v2 then
        match extEnvGet senv v1 with
        | .val (.v128 x) => some (.val (.v128 x) :: senv, ebufs)
        | _ => MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv ebufs
      else MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv ebufs
  | .pure (.bin .or .w32) [v1, v2] =>
      match extEnvGet senv v1, extEnvGet senv v2 with
      | .val (.int .w32 a), .val (.int .w32 b) =>
          if a == 0#32 then some (.val (.int .w32 b) :: senv, ebufs)
          else if b == 0#32 then some (.val (.int .w32 a) :: senv, ebufs)
          else MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv ebufs
      | _, _ => MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv ebufs
  | .pure (.select (.int w)) [vC, vT, vF] =>
      match extEnvGet senv vC, extEnvGet senv vT, extEnvGet senv vF with
      | .val (.bool b), .val (.int w1 a), .val (.int w2 c) =>
          if h1 : w1 = w then if h2 : w2 = w then
            some (.val (.int w (if b then h1 ▸ a else h2 ▸ c)) :: senv, ebufs)
          else MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv ebufs
          else MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv ebufs
      | _, _, _ => MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv ebufs
  | _ => MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv ebufs

private theorem stepKgExtOp_eq (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (op : Op) (senv : List ExtVal) (ebufs : List ExtBuf) :
    stepKgExtOp ecfg symMap allocaMap op senv ebufs =
    MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv ebufs := by
  cases op with
  | isaRaw id argVars =>
      match argVars with
      | [v1, v2] =>
          dsimp only [stepKgExtOp]; split
          · rename_i hCond
            simp only [Bool.and_eq_true, Nat.beq_eq] at hCond; rcases hCond with ⟨rfl, rfl⟩
            cases hG : extEnvGet senv v1 with
            | val v =>
                cases v with
                | v128 x =>
                    simp only [MlKemV5SymEngine.stepExtOp, List.map, hG, MlKemV5SymEngine.extractExtVals, Option.map_some]
                    have hRaw : evalMlKemRaw 835 [.v128 x, .v128 x] = some [.v128 (x ||| x)] := rfl
                    rw [hRaw]; simp [BitVec.or_self]
                | _ => rfl
            | _ => rfl
          · rfl
      | [] | [_] | _ :: _ :: _ :: _ => rfl
  | pure p argVars =>
      cases p with
      | bin bop bw =>
          cases bop <;> try rfl
          cases bw <;> try rfl
          match argVars with
          | [v1, v2] =>
              dsimp only [stepKgExtOp]
              cases h1 : extEnvGet senv v1 <;> try rfl
              rename_i v1v; cases v1v <;> try rfl
              rename_i w1 a; cases w1 <;> try rfl
              cases h2 : extEnvGet senv v2 <;> try rfl
              rename_i v2v; cases v2v <;> try rfl
              rename_i w2 b; cases w2 <;> try rfl
              dsimp only
              by_cases ha : a = 0#32
              · subst ha
                simp only [beq_self_eq_true, ite_true, MlKemV5SymEngine.stepExtOp,
                  MlKemV5SymEngine.stepExtPure, MlKemV5SymEngine.stepExtPureFallback, List.map, h1, h2,
                  MlKemV5SymEngine.extractExtVals, Option.map_some]
                rw [show evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .or .w32)
                    [.int .w32 0#32, .int .w32 b] = .int .w32 (0#32 ||| b) from rfl, BitVec.zero_or]
              · simp only [beq_false_of_ne ha, Bool.false_eq_true, ite_false]
                by_cases hb : b = 0#32
                · subst hb
                  simp only [beq_self_eq_true, ite_true, MlKemV5SymEngine.stepExtOp,
                    MlKemV5SymEngine.stepExtPure, MlKemV5SymEngine.stepExtPureFallback, List.map, h1, h2,
                    MlKemV5SymEngine.extractExtVals, Option.map_some]
                  rw [show evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .or .w32)
                      [.int .w32 a, .int .w32 0#32] = .int .w32 (a ||| 0#32) from rfl, BitVec.or_zero]
                · simp only [beq_false_of_ne hb, Bool.false_eq_true, ite_false]
          | [] | [_] | _ :: _ :: _ :: _ => rfl
      | select ty =>
          cases ty <;> try rfl
          rename_i w
          match argVars with
          | [vC, vT, vF] =>
              dsimp only [stepKgExtOp]
              cases hC : extEnvGet senv vC <;> try rfl
              rename_i vCv; cases vCv <;> try rfl
              rename_i b
              cases hT : extEnvGet senv vT <;> try rfl
              rename_i vTv; cases vTv <;> try rfl
              rename_i w1 a
              cases hF : extEnvGet senv vF <;> try rfl
              rename_i vFv; cases vFv <;> try rfl
              rename_i w2 c
              dsimp only
              by_cases h1 : w1 = w
              · subst h1
                by_cases h2 : w2 = w1
                · subst h2
                  simp only [dite_true, MlKemV5SymEngine.stepExtOp, MlKemV5SymEngine.stepExtPure,
                    MlKemV5SymEngine.stepExtPureFallback, List.map, hC, hT, hF,
                    MlKemV5SymEngine.extractExtVals, Option.map_some]
                  cases b <;> simp [evalCorePureOp, argAt, Val.asBool]
                · simp only [dite_true, h2, dite_false]
              · simp only [h1, dite_false]
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
      | _ => rfl
  | _ => rfl

private def forceExtValListRev : List ExtVal → List ExtVal → List ExtVal
  | [], acc => acc
  | v :: vs, acc =>
      match v with
      | .val (.int w a) => forceExtValListRev vs (.val (.int w a) :: acc)
      | .val (.v128 a) => forceExtValListRev vs (.val (.v128 a) :: acc)
      | .val (.bool b) => forceExtValListRev vs (.val (.bool b) :: acc)
      | .ptr i o => forceExtValListRev vs (.ptr i o :: acc)
      | .ptrPage i o => forceExtValListRev vs (.ptrPage i o :: acc)
      | .ptrPageOff i o => forceExtValListRev vs (.ptrPageOff i o :: acc)
      | .any => forceExtValListRev vs (.any :: acc)

private def forceExtValList (l : List ExtVal) : List ExtVal :=
  (forceExtValListRev l []).reverse

private theorem forceExtValList_eq (l : List ExtVal) : forceExtValList l = l := by
  have hRev : ∀ xs acc, forceExtValListRev xs acc = xs.reverse ++ acc := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons v vs ih =>
        intro acc; cases v with
        | val x => cases x <;> simp [forceExtValListRev, ih]
        | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ | any => simp [forceExtValListRev, ih]
  simp [forceExtValList, hRev]

private def stepKgExtOpsLoop (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal) :
    List Op → List ExtVal → List ExtBuf → Option (List ExtVal × List ExtBuf)
  | [], senv, ebufs => some (senv, ebufs)
  | op :: rest, senv, ebufs =>
      match stepKgExtOp ecfg symMap allocaMap op senv ebufs with
      | none => none
      | some (senv', ebufs') =>
          match op with
          | .store _ _ _ =>
              match ebufs' with
              | [] => stepKgExtOpsLoop ecfg symMap allocaMap rest senv' []
              | ⟨base, len, dq, cb, rc, ch, sl, cl⟩ :: brest =>
                  match sl.reverse.reverse with
                  | [] => stepKgExtOpsLoop ecfg symMap allocaMap rest senv' (⟨base, len, dq, cb, rc, ch, [], cl⟩ :: brest)
                  | h :: t => stepKgExtOpsLoop ecfg symMap allocaMap rest senv' (⟨base, len, dq, cb, rc, ch, h :: t, cl⟩ :: brest)
          | _ =>
              match senv' with
              | [] => stepKgExtOpsLoop ecfg symMap allocaMap rest [] ebufs'
              | .val (.int w a) :: erest => stepKgExtOpsLoop ecfg symMap allocaMap rest (.val (.int w a) :: erest) ebufs'
              | .val (.v128 a) :: erest => stepKgExtOpsLoop ecfg symMap allocaMap rest (.val (.v128 a) :: erest) ebufs'
              | .val (.bool b) :: erest => stepKgExtOpsLoop ecfg symMap allocaMap rest (.val (.bool b) :: erest) ebufs'
              | .ptr i o :: erest => stepKgExtOpsLoop ecfg symMap allocaMap rest (.ptr i o :: erest) ebufs'
              | .ptrPage i o :: erest => stepKgExtOpsLoop ecfg symMap allocaMap rest (.ptrPage i o :: erest) ebufs'
              | .ptrPageOff i o :: erest => stepKgExtOpsLoop ecfg symMap allocaMap rest (.ptrPageOff i o :: erest) ebufs'
              | .any :: erest => stepKgExtOpsLoop ecfg symMap allocaMap rest (.any :: erest) ebufs'

private def stepKgExtOps (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (ops : List Op) (senv : List ExtVal) (ebufs : List ExtBuf) : Option (List ExtVal × List ExtBuf) :=
  match senv, ebufs with
  | [], [] => stepKgExtOpsLoop ecfg symMap allocaMap ops [] []
  | [], eb :: ebs => stepKgExtOpsLoop ecfg symMap allocaMap ops [] (eb :: ebs)
  | x :: xs, [] => stepKgExtOpsLoop ecfg symMap allocaMap ops (x :: xs) []
  | x :: xs, ⟨base, len, dq, cb, rc, ch, sl, cl⟩ :: ebs =>
      match sl.reverse.reverse with
      | [] => stepKgExtOpsLoop ecfg symMap allocaMap ops (x :: xs) (⟨base, len, dq, cb, rc, ch, [], cl⟩ :: ebs)
      | h :: t => stepKgExtOpsLoop ecfg symMap allocaMap ops (x :: xs) (⟨base, len, dq, cb, rc, ch, h :: t, cl⟩ :: ebs)

private theorem stepKgExtOpsLoop_eq (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal) :
    ∀ (ops : List Op) (senv : List ExtVal) (ebufs : List ExtBuf),
      stepKgExtOpsLoop ecfg symMap allocaMap ops senv ebufs =
      MlKemV5SymEngine.stepExtOps ecfg symMap allocaMap ops senv ebufs
  | [], _, _ => rfl
  | op :: rest, senv, ebufs => by
      simp only [stepKgExtOpsLoop, MlKemV5SymEngine.stepExtOps, stepKgExtOp_eq]
      cases MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv ebufs with
      | none => rfl
      | some p =>
          rcases p with ⟨senv', ebufs'⟩
          cases op with
          | store _ _ _ =>
              cases ebufs' with
              | nil => exact stepKgExtOpsLoop_eq ecfg symMap allocaMap rest senv' []
              | cons eb brest =>
                  cases eb with | mk base len dq cb rc ch sl cl =>
                  simp only [List.reverse_reverse]
                  cases sl <;> exact stepKgExtOpsLoop_eq ecfg symMap allocaMap rest senv' _
          | _ =>
              cases senv' with
              | nil => exact stepKgExtOpsLoop_eq ecfg symMap allocaMap rest [] ebufs'
              | cons ev erest =>
                  cases ev with
                  | val x => cases x <;> exact stepKgExtOpsLoop_eq ecfg symMap allocaMap rest _ ebufs'
                  | ptr _ _ | ptrPage _ _ | ptrPageOff _ _ | any => exact stepKgExtOpsLoop_eq ecfg symMap allocaMap rest _ ebufs'

private theorem stepKgExtOps_eq (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (ops : List Op) (senv : List ExtVal) (ebufs : List ExtBuf) :
    stepKgExtOps ecfg symMap allocaMap ops senv ebufs =
    stepExtOpsFast ecfg symMap allocaMap ops senv ebufs := by
  rw [MlKemV5SymEngine.stepExtOpsFast_eq]
  cases senv <;> cases ebufs <;> try exact stepKgExtOpsLoop_eq ecfg symMap allocaMap ops _ _
  rename_i eb _; cases eb with | mk base len dq cb rc ch sl cl =>
  simp only [stepKgExtOps, List.reverse_reverse]
  cases sl <;> exact stepKgExtOpsLoop_eq ecfg symMap allocaMap ops _ _

private def stepKgExtBr (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (blk : V4Block) (sargs : List ExtVal) (ebufs : List ExtBuf) :
    Option (BlockId × List ExtVal × List ExtBuf) :=
  match blk.term with
  | .br nb na =>
      match stepKgExtOps ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
      | none => none
      | some (senv', ebufs') =>
          match forceExtValList (na.map (extEnvGet senv')) with
          | [] => some (nb, [], ebufs')
          | a :: rest => some (nb, a :: rest, ebufs')
  | _ => none

private theorem stepKgExtBr_eq (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (blk : V4Block) (sargs : List ExtVal) (ebufs : List ExtBuf) :
    stepKgExtBr ecfg symMap allocaMap blk sargs ebufs =
    stepExtBr ecfg symMap allocaMap blk sargs ebufs := by
  simp only [stepKgExtBr, stepExtBr, stepKgExtOps_eq, forceExtValList_eq]
  cases blk.term <;> try rfl
  cases stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
  | none => rfl
  | some p =>
      rcases p with ⟨senv', _⟩
      simp only [strictExtValList_id, strictExtBufs_id]
      cases List.map (extEnvGet senv') _ <;> rfl

private def stepKgExtCondBr (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (blk : V4Block) (sargs : List ExtVal) (ebufs : List ExtBuf) :
    Option (ExtVal × BlockId × List ExtVal × BlockId × List ExtVal × List ExtBuf) :=
  match blk.term with
  | .condBr cv tb ta eb ea =>
      match stepKgExtOps ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
      | none => none
      | some (senv', ebufs') =>
          some (extEnvGet senv' cv, tb, forceExtValList (ta.map (extEnvGet senv')),
                eb, forceExtValList (ea.map (extEnvGet senv')), ebufs')
  | _ => none

private theorem stepKgExtCondBr_eq (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (blk : V4Block) (sargs : List ExtVal) (ebufs : List ExtBuf) :
    stepKgExtCondBr ecfg symMap allocaMap blk sargs ebufs =
    stepExtCondBr ecfg symMap allocaMap blk sargs ebufs := by
  simp only [stepKgExtCondBr, stepExtCondBr, stepKgExtOps_eq, forceExtValList_eq]
  cases blk.term <;> try rfl
  cases stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
  | none => rfl
  | some p =>
      rcases p with ⟨_, _⟩
      simp only [strictExtVal_id, strictExtValList_id, strictExtBufs_id]

private def stepKgUninitOp (ecfg : ExtCfg) (bases : Nat → BitVec 64)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (op : Op) (senv : List ExtVal) (segs : List MlKemV5SymEngine.StackSeg) :
    Option (List ExtVal × List MlKemV5SymEngine.StackSeg) :=
  match op with
  | .pure (.bin .or .w32) [v1, v2] =>
      match extEnvGet senv v1, extEnvGet senv v2 with
      | .val (.int .w32 a), .val (.int .w32 b) =>
          if a == 0#32 then some (.val (.int .w32 b) :: senv, segs)
          else if b == 0#32 then some (.val (.int .w32 a) :: senv, segs)
          else MlKemV5SymEngine.stepUninitOp ecfg bases symMap allocaMap op senv segs
      | _, _ => MlKemV5SymEngine.stepUninitOp ecfg bases symMap allocaMap op senv segs
  | _ => MlKemV5SymEngine.stepUninitOp ecfg bases symMap allocaMap op senv segs

private theorem stepKgUninitOp_eq (ecfg : ExtCfg) (bases : Nat → BitVec 64)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (op : Op) (senv : List ExtVal) (segs : List MlKemV5SymEngine.StackSeg) :
    stepKgUninitOp ecfg bases symMap allocaMap op senv segs =
    MlKemV5SymEngine.stepUninitOp ecfg bases symMap allocaMap op senv segs := by
  cases op with
  | pure p argVars =>
      cases p with
      | bin bop bw =>
          cases bop <;> try rfl
          cases bw <;> try rfl
          match argVars with
          | [v1, v2] =>
              dsimp only [stepKgUninitOp]
              cases h1 : extEnvGet senv v1 <;> try rfl
              rename_i v1v; cases v1v <;> try rfl
              rename_i w1 a; cases w1 <;> try rfl
              cases h2 : extEnvGet senv v2 <;> try rfl
              rename_i v2v; cases v2v <;> try rfl
              rename_i w2 b; cases w2 <;> try rfl
              dsimp only
              by_cases ha : a = 0#32
              · subst ha
                simp [MlKemV5SymEngine.stepUninitOp, MlKemV5SymEngine.stepExtPure,
                  MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extValIsExact,
                  h1, h2, MlKemV5SymEngine.extractExtVals,
                  evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.zero_or]
              · simp only [beq_false_of_ne ha, Bool.false_eq_true, ite_false]
                by_cases hb : b = 0#32
                · subst hb
                  simp [MlKemV5SymEngine.stepUninitOp, MlKemV5SymEngine.stepExtPure,
                    MlKemV5SymEngine.stepExtPureFallback, MlKemV5SymEngine.extValIsExact,
                    h1, h2, MlKemV5SymEngine.extractExtVals,
                    evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.or_zero]
                · simp only [beq_false_of_ne hb, Bool.false_eq_true, ite_false]
          | [] | [_] | _ :: _ :: _ :: _ => rfl
      | _ => rfl
  | _ => rfl

private def stepKgUninitOpsLoop (ecfg : ExtCfg) (bases : Nat → BitVec 64)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal) :
    List Op → List ExtVal → List MlKemV5SymEngine.StackSeg → Option (List ExtVal × List MlKemV5SymEngine.StackSeg)
  | [], senv, segs => some (senv, segs)
  | op :: rest, senv, segs =>
      match stepKgUninitOp ecfg bases symMap allocaMap op senv segs with
      | none => none
      | some (senv', segs') =>
          match op with
          | .store _ _ _ =>
              match segs'.reverse.reverse with
              | [] => stepKgUninitOpsLoop ecfg bases symMap allocaMap rest senv' []
              | h :: t => stepKgUninitOpsLoop ecfg bases symMap allocaMap rest senv' (h :: t)
          | _ =>
              match senv' with
              | [] => stepKgUninitOpsLoop ecfg bases symMap allocaMap rest [] segs'
              | .val v :: erest => stepKgUninitOpsLoop ecfg bases symMap allocaMap rest (.val v :: erest) segs'
              | .ptr i o :: erest => stepKgUninitOpsLoop ecfg bases symMap allocaMap rest (.ptr i o :: erest) segs'
              | .ptrPage i o :: erest => stepKgUninitOpsLoop ecfg bases symMap allocaMap rest (.ptrPage i o :: erest) segs'
              | .ptrPageOff i o :: erest => stepKgUninitOpsLoop ecfg bases symMap allocaMap rest (.ptrPageOff i o :: erest) segs'
              | .any :: erest => stepKgUninitOpsLoop ecfg bases symMap allocaMap rest (.any :: erest) segs'

private def stepKgUninitOps (ecfg : ExtCfg) (bases : Nat → BitVec 64)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (ops : List Op) (senv : List ExtVal) (segs : List MlKemV5SymEngine.StackSeg) :
    Option (List ExtVal × List MlKemV5SymEngine.StackSeg) :=
  match senv, segs.reverse.reverse with
  | [], [] => stepKgUninitOpsLoop ecfg bases symMap allocaMap ops [] []
  | [], h :: t => stepKgUninitOpsLoop ecfg bases symMap allocaMap ops [] (h :: t)
  | x :: xs, [] => stepKgUninitOpsLoop ecfg bases symMap allocaMap ops (x :: xs) []
  | x :: xs, h :: t => stepKgUninitOpsLoop ecfg bases symMap allocaMap ops (x :: xs) (h :: t)

private theorem stepKgUninitOps_eq (ecfg : ExtCfg) (bases : Nat → BitVec 64)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (ops : List Op) (senv : List ExtVal) (segs : List MlKemV5SymEngine.StackSeg) :
    stepKgUninitOps ecfg bases symMap allocaMap ops senv segs =
    MlKemV5SymEngine.stepUninitOpsFast ecfg bases symMap allocaMap ops senv segs := by
  rw [MlKemV5SymEngine.stepUninitOpsFast_eq]
  have hLoop : ∀ ops senv segs, stepKgUninitOpsLoop ecfg bases symMap allocaMap ops senv segs =
      MlKemV5SymEngine.stepUninitOps ecfg bases symMap allocaMap ops senv segs := by
    intro ops; induction ops with
    | nil => intro _ _; rfl
    | cons op rest ih =>
        intro senv segs; simp only [stepKgUninitOpsLoop, stepKgUninitOp_eq, MlKemV5SymEngine.stepUninitOps]
        cases MlKemV5SymEngine.stepUninitOp ecfg bases symMap allocaMap op senv segs with
        | none => rfl
        | some p =>
            rcases p with ⟨senv', segs'⟩
            cases op with
            | store _ _ _ =>
                simp only [List.reverse_reverse]
                cases segs' <;> exact ih senv' _
            | _ =>
                cases senv' with
                | nil => exact ih [] segs'
                | cons ev erest => cases ev <;> exact ih _ segs'
  simp only [stepKgUninitOps, List.reverse_reverse]
  cases senv <;> cases segs <;> exact hLoop ops _ _

private theorem wpOps_of_stepKgUninitOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {ecfg : ExtCfg} {bases : Nat → BitVec 64}
    {ops rest : List Op} {senv senv' : List ExtVal}
    {segs segs' : List MlKemV5SymEngine.StackSeg} {R : SepProp} {k : List Val → SepProp}
    (hAlign : ecfg.align0 = true → (bases 0).toNat % 16 = 0)
    (hSym : ∀ s a ev, kgSymMap s a = some ev → ev.Matches bases (.int .w64 (envCtx.symAddr s + BitVec.ofInt 64 a)))
    (hAlloca : ∀ sl off ev, kgAllocaMap sl off = some ev → ev.Matches bases (.int .w64 (ab sl + BitVec.ofInt 64 off)))
    (hEx : extEnvAllExact senv = true) (hWf : ∀ s ∈ segs, s.wf)
    (hStep : stepKgUninitOps ecfg bases kgSymMap kgAllocaMap ops senv segs = some (senv', segs'))
    (hCont : (MlKemV5SymEngine.interpStackSegs (bases 0) segs' ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (senv'.map (ExtVal.eval bases)) k) :
    (MlKemV5SymEngine.interpStackSegs (bases 0) segs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (ops ++ rest) (senv.map (ExtVal.eval bases)) k :=
  MlKemV5SymEngine.wpOps_of_stepUninitOpsFast hAlign hSym hAlloca hEx hWf
    ((stepKgUninitOps_eq _ _ _ _ _ _ _).symm.trans hStep) hCont

private def runKgExtPath (fn : V4Fn) :
    List (Option Bool) → BlockId → List ExtVal → List ExtBuf →
    Option (BlockId × List ExtVal × List ExtBuf × List (ExtVal × Bool))
  | [], b, sargs, ebufs => some (b, sargs, ebufs, [])
  | none :: rest, b, sargs, ebufs =>
      (fn.blocks[b]?).bind fun blk =>
        (stepKgExtBr kgExtCfgAny kgSymMap kgAllocaMap blk sargs ebufs).bind fun (nb, ns, eb') =>
          runKgExtPath fn rest nb ns eb'
  | some takeTrue :: rest, b, sargs, ebufs =>
      (fn.blocks[b]?).bind fun blk =>
        (stepKgExtCondBr kgExtCfgAny kgSymMap kgAllocaMap blk sargs ebufs).bind fun (cv, tb, ts, fb, fs, eb') =>
          let (nb, ns) := if takeTrue then (tb, ts) else (fb, fs)
          (runKgExtPath fn rest nb ns eb').map fun (bEnd, sEnd, ebEnd, cs) =>
            (bEnd, sEnd, ebEnd, (cv, takeTrue) :: cs)

private theorem bufReaches_of_runKgExtPath
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (hAlign : (ab 0).toNat % 16 = 0) :
    ∀ (path : List (Option Bool)) (bStart bEnd : BlockId)
      (sargs sargsOut : List ExtVal) (args : List Val) (ebufs ebufsOut : List ExtBuf)
      (conds : List (ExtVal × Bool)) (m : BufMem),
      (∀ i eb, ebufs[i]? = some eb → eb.base = kgBasesFn (ab 0) envCtx i) →
      runKgExtPath mlkemV5KyberKg_l1 path bStart sargs ebufs = some (bEnd, sargsOut, ebufsOut, conds) →
      (∀ p ∈ conds, ∀ v, p.1.Matches (kgBasesFn (ab 0) envCtx) v → v = .bool p.2) →
      ExtEnvMatches (kgBasesFn (ab 0) envCtx) sargs args →
      ExtBufsMatch (kgBasesFn (ab 0) envCtx) ebufs m →
      (∀ argsEnd m', ExtEnvMatches (kgBasesFn (ab 0) envCtx) sargsOut argsEnd →
        ExtBufsMatch (kgBasesFn (ab 0) envCtx) ebufsOut m' →
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bEnd
          argsEnd rs m' arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bStart
        args rs m arm64BufRawSem
  | [], bStart, bEnd, sargs, sargsOut, args, ebufs, ebufsOut, conds, m, _, hRun, _, hArgs, hM, hCont => by
      simp only [runKgExtPath, Option.some.injEq, Prod.mk.injEq] at hRun
      rcases hRun with ⟨rfl, rfl, rfl, rfl⟩
      exact hCont args m hArgs hM
  | none :: rest, bStart, bEnd, sargs, sargsOut, args, ebufs, ebufsOut, conds, m, hBases, hRun, hConds, hArgs, hM, hCont => by
      simp only [runKgExtPath, Option.bind_eq_some_iff] at hRun
      rcases hRun with ⟨blk, hBlk, ⟨nb, ns, eb'⟩, hBr, hRest⟩
      rw [stepKgExtBr_eq] at hBr
      have hBases' : ∀ i eb, eb'[i]? = some eb → eb.base = kgBasesFn (ab 0) envCtx i := by
        simp only [stepExtBr] at hBr
        cases hT : blk.term <;> rw [hT] at hBr <;> try cases hBr
        cases hOps : stepExtOpsFast kgExtCfgAny kgSymMap kgAllocaMap blk.ops sargs.reverse ebufs with
        | none => rw [hOps] at hBr; cases hBr
        | some p =>
            rcases p with ⟨_, _⟩
            simp only [hOps, strictExtValList_id, strictExtBufs_id, Option.some.injEq, Prod.mk.injEq] at hBr
            rcases hBr with ⟨_, _, rfl⟩
            exact MlKemV5SymEngine.stepExtOpsFast_preserves_bases hOps hBases
      exact MlKemV5SymEngine.bufReaches_br_of_stepExtOpsFast_rel (bases := kgBasesFn (ab 0) envCtx)
        hBlk (fun _ => hAlign) hBases (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx)
        hBr hArgs hM fun nextArgs m' hNextArgs hM' =>
        bufReaches_of_runKgExtPath hAlign rest nb bEnd ns sargsOut nextArgs eb' ebufsOut conds m'
          hBases' hRest hConds hNextArgs hM' hCont
  | some takeTrue :: rest, bStart, bEnd, sargs, sargsOut, args, ebufs, ebufsOut, conds, m, hBases, hRun, hConds, hArgs, hM, hCont => by
      simp only [runKgExtPath, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hRun
      rcases hRun with ⟨blk, hBlk, ⟨cv, tb, ts, fb, fs, eb'⟩, hCBr, ⟨bEnd', sEnd', ebEnd', cs⟩, hRest, hEq⟩
      cases hEq
      rw [stepKgExtCondBr_eq] at hCBr
      have hBases' : ∀ i eb, eb'[i]? = some eb → eb.base = kgBasesFn (ab 0) envCtx i := by
        simp only [stepExtCondBr] at hCBr
        cases hT : blk.term <;> rw [hT] at hCBr <;> try cases hCBr
        cases hOps : stepExtOpsFast kgExtCfgAny kgSymMap kgAllocaMap blk.ops sargs.reverse ebufs with
        | none => rw [hOps] at hCBr; cases hCBr
        | some p =>
            rcases p with ⟨_, _⟩
            simp only [hOps, strictExtVal_id, strictExtValList_id, strictExtBufs_id, Option.some.injEq, Prod.mk.injEq] at hCBr
            rcases hCBr with ⟨_, _, _, _, _, rfl⟩
            exact MlKemV5SymEngine.stepExtOpsFast_preserves_bases hOps hBases
      refine MlKemV5SymEngine.bufReaches_condBr_of_stepExtOpsFast_rel (bases := kgBasesFn (ab 0) envCtx)
        (cond := takeTrue) hBlk (fun _ => hAlign) hBases (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx)
        hCBr (hConds (cv, takeTrue) List.mem_cons_self) hArgs hM fun tArgs eArgs m' hTArgs hEArgs hM' => ?_
      cases takeTrue <;> dsimp only at hRest ⊢
      · exact bufReaches_of_runKgExtPath hAlign rest fb bEnd' fs sEnd' eArgs eb' ebEnd' cs m'
          hBases' hRest (fun p hp => hConds p (List.mem_cons_of_mem _ hp)) hEArgs hM' hCont
      · exact bufReaches_of_runKgExtPath hAlign rest tb bEnd' ts sEnd' tArgs eb' ebEnd' cs m'
          hBases' hRest (fun p hp => hConds p (List.mem_cons_of_mem _ hp)) hTArgs hM' hCont

private theorem kgForceTrie_eq {α β : Type} (t : MlKemV5SymEngine.NatTrie α) (k : MlKemV5SymEngine.NatTrie α → β) :
    MlKemV5RejKeccak.forceTrie t k = k t := by
  cases t <;> rfl

private theorem kg_land7_eq_mod8 (n : Nat) : Nat.land n 7 = n % 8 :=
  Nat.and_two_pow_sub_one_eq_mod n 3

private theorem kg_shr3_eq_div8 (n : Nat) : Nat.shiftRight n 3 = n / 8 :=
  Nat.shiftRight_eq_div_pow n 3

private def kgMemWEq : MemW → MemW → Bool
  | .w8, .w8 | .w16, .w16 | .w32, .w32 | .w64, .w64 | .w128, .w128 => true
  | _, _ => false

private theorem kgMemWEq_eq (a b : MemW) : kgMemWEq a b = (a == b) := by
  cases a <;> cases b <;> rfl

private structure KGChunk8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def KGChunk8.get {α : Type} (c : KGChunk8 α) (k : Nat) : α :=
  match k with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | _ => c.a7

private def kgChunksToList {α : Type} : List (KGChunk8 α) → List α
  | [] => []
  | c :: rest => c.a0 :: c.a1 :: c.a2 :: c.a3 :: c.a4 :: c.a5 :: c.a6 :: c.a7 :: kgChunksToList rest

private def kgChunksGetD {α : Type} (dflt : α) : List (KGChunk8 α) → Nat → Nat → α
  | [], _, _ => dflt
  | c :: _, 0, m => c.get m
  | _ :: rest, q + 1, m => kgChunksGetD dflt rest q m

private theorem kgChunksGetD_eq {α : Type} (dflt : α) :
    ∀ (cs : List (KGChunk8 α)) (j : Nat),
      kgChunksGetD dflt cs (Nat.div j 8) (Nat.mod j 8) = (kgChunksToList cs).getD j dflt
  | [], j => by simp [kgChunksGetD, kgChunksToList]
  | c :: rest, j => by
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · have hDiv : Nat.div (k + 8) 8 = Nat.div k 8 + 1 := by change (k + 8) / 8 = k / 8 + 1; omega
        have hMod : Nat.mod (k + 8) 8 = Nat.mod k 8 := by change (k + 8) % 8 = k % 8; omega
        rw [hDiv, hMod]; exact kgChunksGetD_eq dflt rest k

private inductive KGChunkEnv (α : Type) where
  | c0 (r : List (KGChunk8 α))
  | c1 (a0 : α) (r : List (KGChunk8 α))
  | c2 (a0 a1 : α) (r : List (KGChunk8 α))
  | c3 (a0 a1 a2 : α) (r : List (KGChunk8 α))
  | c4 (a0 a1 a2 a3 : α) (r : List (KGChunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (r : List (KGChunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : List (KGChunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : List (KGChunk8 α))

private def KGChunkEnv.push {α : Type} (e : KGChunkEnv α) (v : α) : KGChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def KGChunkEnv.pushList {α : Type} (e : KGChunkEnv α) : List α → KGChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def KGChunkEnv.ofArgs {α : Type} (args : List α) : KGChunkEnv α :=
  (KGChunkEnv.c0 []).pushList args

private def KGChunkEnv.getD {α : Type} (e : KGChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => kgChunksGetD dflt r (Nat.div i 8) (Nat.mod i 8)
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => kgChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => kgChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => kgChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => kgChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => kgChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => kgChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => kgChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)

private def KGChunkEnv.toList {α : Type} : KGChunkEnv α → List α
  | .c0 r => kgChunksToList r
  | .c1 a0 r => a0 :: kgChunksToList r
  | .c2 a0 a1 r => a0 :: a1 :: kgChunksToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: kgChunksToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: kgChunksToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: kgChunksToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: kgChunksToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: kgChunksToList r

private theorem KGChunkEnv.toList_push {α : Type} (e : KGChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by cases e <;> rfl

private theorem KGChunkEnv.toList_pushList {α : Type} :
    ∀ (e : KGChunkEnv α) (vs : List α), (e.pushList vs).toList = vs.reverse ++ e.toList
  | _, [] => rfl
  | e, v :: vs => by simp [KGChunkEnv.pushList, toList_pushList, toList_push]

private theorem KGChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (KGChunkEnv.ofArgs args).toList = args.reverse := by
  simpa [KGChunkEnv.ofArgs, KGChunkEnv.toList, kgChunksToList] using
    KGChunkEnv.toList_pushList (KGChunkEnv.c0 []) args

private theorem KGChunkEnv.getD_eq {α : Type} (e : KGChunkEnv α) (i : Nat) (dflt : α) :
    e.getD i dflt = e.toList.getD i dflt := by
  cases e <;> dsimp only [KGChunkEnv.getD, KGChunkEnv.toList]
  · exact kgChunksGetD_eq dflt _ i
  · rcases i with _ | j <;> first | rfl | exact kgChunksGetD_eq dflt _ j
  · rcases i with _ | _ | j <;> first | rfl | exact kgChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | j <;> first | rfl | exact kgChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | j <;> first | rfl | exact kgChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact kgChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact kgChunksGetD_eq dflt _ j
  · rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact kgChunksGetD_eq dflt _ j

private def kgEnvGetFE (fe : KGChunkEnv ExtVal) (v : VarId) : ExtVal :=
  fe.getD v (.val (.int .w64 0#64))

private theorem kgEnvGetFE_eq {fe : KGChunkEnv ExtVal} {senv : List ExtVal}
    (hE : fe.toList = senv) (v : VarId) : kgEnvGetFE fe v = extEnvGet senv v := by
  rw [← hE]; exact fe.getD_eq v (.val (.int .w64 0#64))

private def strictKGFE {β : Type} (fe : KGChunkEnv ExtVal) (k : KGChunkEnv ExtVal → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r)
  | .c2 a0 a1 r => k (.c2 a0 a1 r) | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r) | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictKGFE_eq {β : Type} (fe : KGChunkEnv ExtVal) (k : KGChunkEnv ExtVal → β) :
    strictKGFE fe k = k fe := by cases fe <;> rfl

private abbrev KgSlotsTrie := MlKemV5SymEngine.NatTrie (Nat × MemW × ExtVal)

private def kgSlotsWf (slots : List (Nat × MemW × ExtVal)) : Prop :=
  (∀ s ∈ slots, s.1 % 8 = 0 ∧ (s.2.1 = .w64 ∨ s.2.1 = .w128)) ∧
  (∀ s1 ∈ slots, ∀ s2 ∈ slots, s1 = s2 ∨ s1.1 + s1.2.1.bytes ≤ s2.1 ∨ s2.1 + s2.2.1.bytes ≤ s1.1)

private def kgTrieEquiv (tr : KgSlotsTrie) (slots : List (Nat × MemW × ExtVal)) : Prop :=
  kgSlotsWf slots ∧
  ∀ k s, tr.get? k = some s ↔ s ∈ slots ∧ (k = s.1 / 8 ∨ (s.2.1 = .w128 ∧ k = (s.1 + 8) / 8))

private def kgTrieLookup (off : Nat) (w : MemW) (tr : KgSlotsTrie) : Option ExtVal :=
  if Nat.beq (Nat.land off 7) 0 && (kgMemWEq w .w64 || kgMemWEq w .w128) then
    match tr.get? (Nat.shiftRight off 3) with
    | some (o, w', ev) => if Nat.beq o off && kgMemWEq w' w then some ev else none
    | none => none
  else none

private theorem lookupSlot_eq_some_of_mem_disj {off : Nat} {w : MemW} {ev : ExtVal} :
    ∀ {slots : List (Nat × MemW × ExtVal)},
      (∀ s1 ∈ slots, ∀ s2 ∈ slots, s1 = s2 ∨ s1.1 + s1.2.1.bytes ≤ s2.1 ∨ s2.1 + s2.2.1.bytes ≤ s1.1) →
      (off, w, ev) ∈ slots → lookupSlot off w slots = some ev
  | [], _, h => nomatch h
  | (o', w', ev') :: rest, hDisj, hMem => by
      simp only [lookupSlot]
      rcases List.mem_cons.mp hMem with hEq | hInRest
      · cases hEq; simp
      · have hD := hDisj (o', w', ev') List.mem_cons_self (off, w, ev) (List.mem_cons_of_mem _ hInRest)
        rcases hD with hEq | hLt | hGt
        · cases hEq; simp
        · have hNe : o' ≠ off := by cases w' <;> simp [MemW.bytes] at hLt <;> omega
          simp [hNe]
          exact lookupSlot_eq_some_of_mem_disj (fun a ha b hb => hDisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hInRest
        · have hNe : o' ≠ off := by cases w <;> simp [MemW.bytes] at hGt <;> omega
          simp [hNe]
          exact lookupSlot_eq_some_of_mem_disj (fun a ha b hb => hDisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hInRest

private theorem kgTrieLookup_eq {tr : KgSlotsTrie} {slots : List (Nat × MemW × ExtVal)}
    (hEq : kgTrieEquiv tr slots) (off : Nat) (w : MemW) :
    kgTrieLookup off w tr = lookupSlot off w slots := by
  unfold kgTrieLookup
  by_cases hC : (Nat.beq (Nat.land off 7) 0 && (kgMemWEq w .w64 || kgMemWEq w .w128)) = true
  · simp only [hC, ↓reduceIte, kg_shr3_eq_div8]
    cases hG : tr.get? (off / 8) with
    | none =>
        cases hL : lookupSlot off w slots with
        | none => rfl
        | some ev =>
            have hMem := MlKemV5SymEngine.lookupSlot_mem hL
            have hSome := (hEq.2 (off / 8) (off, w, ev)).mpr ⟨hMem, Or.inl rfl⟩
            rw [hG] at hSome; cases hSome
    | some s =>
        rcases s with ⟨o, w', ev⟩
        have ⟨hMem, hK⟩ := (hEq.2 (off / 8) (o, w', ev)).mp hG
        by_cases hMatch : (Nat.beq o off && kgMemWEq w' w) = true
        · simp only [hMatch, ↓reduceIte]
          simp only [Bool.and_eq_true, Nat.beq_eq, kgMemWEq_eq, beq_iff_eq] at hMatch
          rcases hMatch with ⟨rfl, rfl⟩
          exact (lookupSlot_eq_some_of_mem_disj hEq.1.2 hMem).symm
        · simp only [hMatch]
          cases hL : lookupSlot off w slots with
          | none => rfl
          | some ev2 =>
              have hMem2 := MlKemV5SymEngine.lookupSlot_mem hL
              have hSome2 := (hEq.2 (off / 8) (off, w, ev2)).mpr ⟨hMem2, Or.inl rfl⟩
              rw [hG] at hSome2; cases hSome2
              simp [kgMemWEq_eq] at hMatch
  · simp only [hC]
    cases hL : lookupSlot off w slots with
    | none => rfl
    | some ev =>
        have hMem := MlKemV5SymEngine.lookupSlot_mem hL
        have ⟨hM8, hW⟩ := hEq.1.1 (off, w, ev) hMem
        have hCT : (Nat.beq (Nat.land off 7) 0 && (kgMemWEq w .w64 || kgMemWEq w .w128)) = true := by
          simp only [Bool.and_eq_true, Nat.beq_eq, kg_land7_eq_mod8, Bool.or_eq_true, kgMemWEq_eq, beq_iff_eq]
          exact ⟨hM8, hW⟩
        exact absurd hCT hC

private def kgTrieClearSlot (k : Nat) (tr : KgSlotsTrie) : KgSlotsTrie :=
  match tr.get? k with
  | none => tr
  | some (o, .w128, _) => (tr.set (Nat.shiftRight o 3) none).set (Nat.shiftRight (o + 8) 3) none
  | some _ => tr.set k none

private theorem kg_mem_dropOverlapSlots (off len : Nat) :
    ∀ (slots : List (Nat × MemW × ExtVal)) (s : Nat × MemW × ExtVal),
      s ∈ MlKemV5SymEngine.dropOverlapSlots off len slots ↔
        s ∈ slots ∧ (off + len ≤ s.1 ∨ s.1 + s.2.1.bytes ≤ off)
  | [], _ => by simp [MlKemV5SymEngine.dropOverlapSlots]
  | (o, w, ev) :: rest, s => by
      simp only [MlKemV5SymEngine.dropOverlapSlots]
      split
      · rename_i hD
        rw [MlKemV5SymEngine.disjointRange_iff] at hD
        simp only [List.mem_cons, kg_mem_dropOverlapSlots off len rest s]
        constructor
        · rintro (rfl | ⟨hIn, hDisj⟩)
          · exact ⟨Or.inl rfl, hD.symm⟩
          · exact ⟨Or.inr hIn, hDisj⟩
        · rintro ⟨rfl | hIn, hDisj⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hIn, hDisj⟩
      · rename_i hND
        rw [Bool.not_eq_true, Bool.eq_false_iff, ne_eq, MlKemV5SymEngine.disjointRange_iff] at hND
        simp only [List.mem_cons, kg_mem_dropOverlapSlots off len rest s]
        constructor
        · rintro ⟨hIn, hDisj⟩; exact ⟨Or.inr hIn, hDisj⟩
        · rintro ⟨rfl | hIn, hDisj⟩
          · exact absurd hDisj.symm hND
          · exact ⟨hIn, hDisj⟩

private theorem kgTrieClearSlot_equiv {tr : KgSlotsTrie} {slots : List (Nat × MemW × ExtVal)}
    (hEq : kgTrieEquiv tr slots) (off : Nat) (hOff : off % 8 = 0) :
    kgTrieEquiv (kgTrieClearSlot (off / 8) tr) (MlKemV5SymEngine.dropOverlapSlots off 8 slots) := by
  have hDropMem := kg_mem_dropOverlapSlots off 8 slots
  have hWf : kgSlotsWf (MlKemV5SymEngine.dropOverlapSlots off 8 slots) :=
    ⟨fun s hs => hEq.1.1 s ((hDropMem s).mp hs).1,
     fun s1 h1 s2 h2 => hEq.1.2 s1 ((hDropMem s1).mp h1).1 s2 ((hDropMem s2).mp h2).1⟩
  refine ⟨hWf, fun k s => ?_⟩
  unfold kgTrieClearSlot
  cases hG : tr.get? (off / 8) with
  | none =>
      rw [hEq.2 k s, hDropMem s]
      constructor
      · rintro ⟨hs, hk⟩
        refine ⟨⟨hs, ?_⟩, hk⟩
        have ⟨hS8, hSW⟩ := hEq.1.1 s hs
        by_contra hOv
        have hHit : off / 8 = s.1 / 8 ∨ (s.2.1 = .w128 ∧ off / 8 = (s.1 + 8) / 8) := by
          rcases hSW with hW | hW <;> simp [hW, MemW.bytes] at hOv ⊢ <;> omega
        have hSome := (hEq.2 (off / 8) s).mpr ⟨hs, hHit⟩
        rw [hG] at hSome; cases hSome
      · rintro ⟨⟨hs, _⟩, hk⟩; exact ⟨hs, hk⟩
  | some s0 =>
      rcases s0 with ⟨o0, w0, ev0⟩
      have ⟨hMem0, hK0⟩ := (hEq.2 (off / 8) (o0, w0, ev0)).mp hG
      have ⟨hO08, hW0⟩ := hEq.1.1 (o0, w0, ev0) hMem0
      dsimp only at hO08 hW0 hK0
      have hNotDisj0 : ¬ (off + 8 ≤ o0 ∨ o0 + w0.bytes ≤ off) := by
        rcases hK0 with h1 | ⟨h128, h2⟩
        · rcases hW0 with hW | hW <;> simp [hW, MemW.bytes] <;> omega
        · simp [h128, MemW.bytes]; omega
      cases hW0Eq : w0 with
      | w128 =>
          simp only [MlKemV5SymEngine.NatTrie.get?_set, kg_shr3_eq_div8]
          by_cases hK2 : k = (o0 + 8) / 8
          · simp only [hK2, ↓reduceIte, reduceCtorEq, false_iff, not_and]
            intro hs hk; rw [hDropMem] at hs
            have hSame : s = (o0, .w128, ev0) := by
              have hSome := (hEq.2 ((o0 + 8) / 8) s).mpr ⟨hs.1, hk⟩
              have hSome0 := (hEq.2 ((o0 + 8) / 8) (o0, .w128, ev0)).mpr ⟨hW0Eq ▸ hMem0, Or.inr ⟨rfl, rfl⟩⟩
              rw [hSome] at hSome0; exact Option.some.inj hSome0
            subst hSame; exact hNotDisj0 (by simpa [hW0Eq] using hs.2)
          · simp only [hK2, ↓reduceIte]
            by_cases hK1 : k = o0 / 8
            · simp only [hK1, ↓reduceIte, reduceCtorEq, false_iff, not_and]
              intro hs hk; rw [hDropMem] at hs
              have hSame : s = (o0, .w128, ev0) := by
                have hSome := (hEq.2 (o0 / 8) s).mpr ⟨hs.1, hk⟩
                have hSome0 := (hEq.2 (o0 / 8) (o0, .w128, ev0)).mpr ⟨hW0Eq ▸ hMem0, Or.inl rfl⟩
                rw [hSome] at hSome0; exact Option.some.inj hSome0
              subst hSame; exact hNotDisj0 (by simpa [hW0Eq] using hs.2)
            · simp only [hK1, ↓reduceIte, hEq.2 k s, hDropMem s]
              constructor
              · rintro ⟨hs, hk⟩
                refine ⟨⟨hs, ?_⟩, hk⟩
                have hNe : s ≠ (o0, .w128, ev0) := by
                  intro hE; subst hE; rcases hk with h1 | ⟨_, h2⟩ <;> [exact hK1 h1; exact hK2 h2]
                have hDisjS := hEq.1.2 s hs (o0, .w128, ev0) (hW0Eq ▸ hMem0)
                dsimp only at hDisjS
                rcases hDisjS with hE | hL | hR
                · exact absurd hE hNe
                · right; omega
                · simp only [MemW.bytes] at hR; left; omega
              · rintro ⟨⟨hs, _⟩, hk⟩; exact ⟨hs, hk⟩
      | w64 =>
          simp only [MlKemV5SymEngine.NatTrie.get?_set]
          have hO0Eq : o0 = off := by
            rcases hK0 with h1 | ⟨h128, _⟩
            · omega
            · rw [hW0Eq] at h128; cases h128
          by_cases hK1 : k = off / 8
          · simp only [hK1, ↓reduceIte, reduceCtorEq, false_iff, not_and]
            intro hs hk; rw [hDropMem] at hs
            have hSome := (hEq.2 (off / 8) s).mpr ⟨hs.1, hk⟩
            rw [hG] at hSome; cases hSome
            exact hNotDisj0 (by simpa [hW0Eq] using hs.2)
          · simp only [hK1, ↓reduceIte, hEq.2 k s, hDropMem s]
            constructor
            · rintro ⟨hs, hk⟩
              refine ⟨⟨hs, ?_⟩, hk⟩
              have hNe : s ≠ (o0, .w64, ev0) := by
                intro hE; subst hE; rcases hk with h1 | ⟨h128, _⟩
                · exact hK1 (by omega)
                · simp at h128
              have hDisjS := hEq.1.2 s hs (o0, .w64, ev0) (hW0Eq ▸ hMem0)
              dsimp only at hDisjS
              rcases hDisjS with hE | hL | hR
              · exact absurd hE hNe
              · right; omega
              · simp only [MemW.bytes] at hR; left; omega
            · rintro ⟨⟨hs, _⟩, hk⟩; exact ⟨hs, hk⟩
      | w8 | w16 | w32 => simp [hW0Eq] at hW0

private def kgTrieStore (off : Nat) (w : MemW) (sv : ExtVal) (tr : KgSlotsTrie) : KgSlotsTrie :=
  match w with
  | .w64 =>
      let k := Nat.shiftRight off 3
      (kgTrieClearSlot k tr).set k (some (off, .w64, sv))
  | .w128 =>
      let k0 := Nat.shiftRight off 3
      let k1 := Nat.shiftRight (off + 8) 3
      let tr1 := kgTrieClearSlot k1 (kgTrieClearSlot k0 tr)
      (tr1.set k0 (some (off, .w128, sv))).set k1 (some (off, .w128, sv))
  | _ => tr

private theorem kgTrieStore_equiv {tr : KgSlotsTrie} {slots : List (Nat × MemW × ExtVal)}
    (hEq : kgTrieEquiv tr slots) {off : Nat} (hOff : off % 8 = 0)
    {w : MemW} (hW : w = .w64 ∨ w = .w128) (sv : ExtVal) :
    kgTrieEquiv (kgTrieStore off w sv tr) ((off, w, sv) :: MlKemV5SymEngine.dropOverlapSlots off w.bytes slots) := by
  have hDropMem : ∀ n s, s ∈ MlKemV5SymEngine.dropOverlapSlots off n slots ↔
      s ∈ slots ∧ (off + n ≤ s.1 ∨ s.1 + s.2.1.bytes ≤ off) := fun n s => kg_mem_dropOverlapSlots off n slots s
  have hWfNew : kgSlotsWf ((off, w, sv) :: MlKemV5SymEngine.dropOverlapSlots off w.bytes slots) := by
    refine ⟨fun s hs => ?_, fun s1 h1 s2 h2 => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hR
      · exact ⟨hOff, hW⟩
      · exact hEq.1.1 s ((hDropMem _ s).mp hR).1
    · rcases List.mem_cons.mp h1 with rfl | h1R <;> rcases List.mem_cons.mp h2 with rfl | h2R
      · exact Or.inl rfl
      · exact Or.inr ((hDropMem _ s2).mp h2R).2
      · have hD := ((hDropMem _ s1).mp h1R).2; exact Or.inr hD.symm
      · exact hEq.1.2 s1 ((hDropMem _ s1).mp h1R).1 s2 ((hDropMem _ s2).mp h2R).1
  refine ⟨hWfNew, fun k s => ?_⟩
  rcases hW with rfl | rfl
  · have hCl := kgTrieClearSlot_equiv hEq off hOff
    unfold kgTrieStore
    simp only [MlKemV5SymEngine.NatTrie.get?_set, kg_shr3_eq_div8, List.mem_cons]
    by_cases hK : k = off / 8
    · subst hK; simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro hS; cases hS; exact ⟨Or.inl rfl, Or.inl rfl⟩
      · rintro ⟨rfl | hIn, hPos⟩
        · rfl
        · have ⟨hS8, hSW⟩ := hCl.1.1 s hIn
          have hD := ((hDropMem 8 s).mp hIn).2
          rcases hPos with h1 | ⟨h128, h2⟩
          · rcases hSW with hW | hW <;> simp [hW, MemW.bytes] at hD <;> omega
          · simp [h128, MemW.bytes] at hD; omega
    · simp only [hK, ↓reduceIte, hCl.2 k s]
      constructor
      · rintro ⟨hIn, hPos⟩; exact ⟨Or.inr hIn, hPos⟩
      · rintro ⟨rfl | hIn, hPos⟩
        · rcases hPos with h1 | ⟨h128, _⟩
          · exact absurd h1 hK
          · simp at h128
        · exact ⟨hIn, hPos⟩
  · have hCl1 := kgTrieClearSlot_equiv hEq off hOff
    have hCl2 := kgTrieClearSlot_equiv hCl1 (off + 8) (by omega)
    have hDrop16 : ∀ s, s ∈ MlKemV5SymEngine.dropOverlapSlots (off + 8) 8 (MlKemV5SymEngine.dropOverlapSlots off 8 slots) ↔
        s ∈ MlKemV5SymEngine.dropOverlapSlots off 16 slots := fun s => by
      rw [kg_mem_dropOverlapSlots, kg_mem_dropOverlapSlots, kg_mem_dropOverlapSlots]
      constructor
      · rintro ⟨⟨hs, hD1⟩, hD2⟩
        have ⟨hS8, hSW⟩ := hEq.1.1 s hs
        refine ⟨hs, ?_⟩
        rcases hSW with hW | hW <;> simp [hW, MemW.bytes] at hD1 hD2 ⊢ <;> omega
      · rintro ⟨hs, hD⟩; exact ⟨⟨hs, by omega⟩, by omega⟩
    unfold kgTrieStore
    simp only [MlKemV5SymEngine.NatTrie.get?_set, kg_shr3_eq_div8, List.mem_cons]
    by_cases hK2 : k = (off + 8) / 8
    · subst hK2; simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro hS; cases hS; exact ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨rfl | hIn, hPos⟩
        · rfl
        · have ⟨hS8, hSW⟩ := hEq.1.1 s ((hDropMem 16 s).mp hIn).1
          have hD := ((hDropMem 16 s).mp hIn).2
          rcases hPos with h1 | ⟨h128, h2⟩
          · rcases hSW with hW | hW <;> simp [hW, MemW.bytes] at hD <;> omega
          · simp [h128, MemW.bytes] at hD; omega
    · simp only [hK2, ↓reduceIte]
      by_cases hK1 : k = off / 8
      · subst hK1; simp only [↓reduceIte, Option.some.injEq]
        constructor
        · intro hS; cases hS; exact ⟨Or.inl rfl, Or.inl rfl⟩
        · rintro ⟨rfl | hIn, hPos⟩
          · rfl
          · have ⟨hS8, hSW⟩ := hEq.1.1 s ((hDropMem 16 s).mp hIn).1
            have hD := ((hDropMem 16 s).mp hIn).2
            rcases hPos with h1 | ⟨h128, h2⟩
            · rcases hSW with hW | hW <;> simp [hW, MemW.bytes] at hD <;> omega
            · simp [h128, MemW.bytes] at hD; omega
      · simp only [hK1, ↓reduceIte, hCl2.2 k s, hDrop16 s]
        constructor
        · rintro ⟨hIn, hPos⟩; exact ⟨Or.inr hIn, hPos⟩
        · rintro ⟨rfl | hIn, hPos⟩
          · rcases hPos with h1 | ⟨_, h2⟩
            · exact absurd h1 hK1
            · exact absurd h2 hK2
          · exact ⟨hIn, hPos⟩

private structure KgFastBuf where
  base : BitVec 64
  len : Nat
  dq : Dfrac
  constBytes : Option (List (BitVec 8))
  readConst : Bool
  chunk16 : Option (Nat → BitVec 128)
  slots : KgSlotsTrie
  clobbered : List (Nat × Nat)

private def KgFastBuf.Equiv (fb : KgFastBuf) (eb : ExtBuf) : Prop :=
  fb.base = eb.base ∧ fb.len = eb.len ∧ fb.dq = eb.dq ∧ fb.constBytes = eb.constBytes ∧
  fb.readConst = eb.readConst ∧ fb.chunk16 = eb.chunk16 ∧ fb.clobbered = eb.clobbered ∧
  kgTrieEquiv fb.slots eb.slots

private def kgFastBufLoad (allowAny : Bool) (fb : KgFastBuf) (w : MemW) (off : Nat) : Option ExtVal :=
  if Nat.ble (off + w.bytes) fb.len then
    match kgTrieLookup off w fb.slots with
    | some ev => some ev
    | none =>
        let fromConst :=
          if fb.readConst && allDisjoint fb.clobbered off w.bytes then
            fb.constBytes.map fun cb => .val (Val.decodeLE w ((cb.drop off).take w.bytes))
          else none
        let res :=
          match w with
          | .w128 =>
              if Nat.beq (Nat.land off 15) 0 && allDisjoint fb.clobbered off 16 then
                match fb.chunk16 with
                | some f => some (.val (.v128 (f (Nat.shiftRight off 4))))
                | none => fromConst
              else fromConst
          | _ => fromConst
        match res with
        | some ev => some ev
        | none => if allowAny then some .any else none
  else none

private theorem kgFastBufLoad_eq {fb : KgFastBuf} {eb : ExtBuf} (hEq : fb.Equiv eb)
    (allowAny : Bool) (w : MemW) (off : Nat) :
    kgFastBufLoad allowAny fb w off = MlKemV5SymEngine.extBufLoad allowAny eb w off := by
  rcases hEq with ⟨_, hL, _, hCb, hRc, hCh, hCl, hTr⟩
  unfold kgFastBufLoad MlKemV5SymEngine.extBufLoad
  have hMod16 : Nat.land off 15 = off % 16 := Nat.and_two_pow_sub_one_eq_mod off 4
  have hDiv16 : Nat.shiftRight off 4 = off / 16 := Nat.shiftRight_eq_div_pow off 4
  cases w <;> (simp only [kgTrieLookup_eq hTr, hL, hCb, hRc, hCh, hCl, hMod16, hDiv16]; rfl)

private def kgFastBufStore (fb : KgFastBuf) (w : MemW) (off : Nat) (sv : ExtVal) : Option KgFastBuf :=
  if MlKemV5BufSim.isDfracFull fb.dq && Nat.ble (off + w.bytes) fb.len && Nat.beq (Nat.land off 7) 0 && (kgMemWEq w .w64 || kgMemWEq w .w128) then
    let slots' := if MlKemV5SymEngine.extValMatchesWidth w sv then kgTrieStore off w sv fb.slots
                  else match w with
                       | .w64 => kgTrieClearSlot (Nat.shiftRight off 3) fb.slots
                       | .w128 => kgTrieClearSlot (Nat.shiftRight (off + 8) 3) (kgTrieClearSlot (Nat.shiftRight off 3) fb.slots)
                       | _ => fb.slots
    let newClob := if fb.constBytes.isSome || fb.chunk16.isSome then (off, w.bytes) :: fb.clobbered else fb.clobbered
    MlKemV5RejKeccak.forceTrie slots' fun sl'' =>
      some { fb with slots := sl'', clobbered := newClob }
  else none

private theorem kgFastBufStore_equiv {fb : KgFastBuf} {eb : ExtBuf} (hEq : fb.Equiv eb)
    {w : MemW} {off : Nat} {sv : ExtVal} {fb' : KgFastBuf}
    (hSt : kgFastBufStore fb w off sv = some fb') :
    ∃ eb', MlKemV5SymEngine.extBufStore eb w off sv = some eb' ∧ fb'.Equiv eb' := by
  rcases hEq with ⟨hB, hL, hDq, hCb, hRc, hCh, hCl, hTr⟩
  unfold kgFastBufStore at hSt
  split at hSt
  · rename_i hCond
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, kg_land7_eq_mod8, Bool.or_eq_true, kgMemWEq_eq, beq_iff_eq] at hCond
    rcases hCond with ⟨⟨⟨hFull, hFit⟩, hOff8⟩, hW⟩
    rw [kgForceTrie_eq] at hSt; cases hSt
    unfold MlKemV5SymEngine.extBufStore
    have hFull' : MlKemV5BufSim.isDfracFull eb.dq = true := by rw [← hDq]; exact hFull
    have hFit' : Nat.ble (off + w.bytes) eb.len = true := by rw [← hL, Nat.ble_eq]; exact hFit
    simp only [hFull', hFit', Bool.and_self, ↓reduceIte]
    refine ⟨_, rfl, hB, hL, hDq, hCb, hRc, hCh, by simp [hCb, hCh, hCl], ?_⟩
    cases hMW : MlKemV5SymEngine.extValMatchesWidth w sv with
    | true =>
        simp only [↓reduceIte]
        exact kgTrieStore_equiv hTr hOff8 hW sv
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hW with rfl | rfl
        · change kgTrieEquiv (kgTrieClearSlot (off >>> 3) fb.slots) (MlKemV5SymEngine.dropOverlapSlots off 8 eb.slots)
          rw [Nat.shiftRight_eq_div_pow]
          exact kgTrieClearSlot_equiv hTr off hOff8
        · have hCl1 := kgTrieClearSlot_equiv hTr off hOff8
          have hCl2 := kgTrieClearSlot_equiv hCl1 (off + 8) (by omega)
          have hDropEq : MlKemV5SymEngine.dropOverlapSlots (off + 8) 8 (MlKemV5SymEngine.dropOverlapSlots off 8 eb.slots) =
              MlKemV5SymEngine.dropOverlapSlots off 16 eb.slots := by
            have hGo : ∀ sl : List (Nat × MemW × ExtVal),
                (∀ s ∈ sl, s.1 % 8 = 0 ∧ (s.2.1 = .w64 ∨ s.2.1 = .w128)) →
                MlKemV5SymEngine.dropOverlapSlots (off + 8) 8 (MlKemV5SymEngine.dropOverlapSlots off 8 sl) =
                  MlKemV5SymEngine.dropOverlapSlots off 16 sl := by
              intro sl; induction sl with
              | nil => intro _; rfl
              | cons s rest ih =>
                  intro hAll
                  rcases s with ⟨o, sw, sev⟩
                  have ⟨hS8, hSW⟩ := hAll (o, sw, sev) List.mem_cons_self
                  dsimp only at hS8 hSW
                  have ih' := ih fun x hx => hAll x (List.mem_cons_of_mem _ hx)
                  simp only [MlKemV5SymEngine.dropOverlapSlots]
                  by_cases hD1 : MlKemV5BufSim.disjointRange o sw.bytes off 8 = true
                  · simp only [hD1, ↓reduceIte, MlKemV5SymEngine.dropOverlapSlots]
                    by_cases hD2 : MlKemV5BufSim.disjointRange o sw.bytes (off + 8) 8 = true
                    · have hD16 : MlKemV5BufSim.disjointRange o sw.bytes off 16 = true := by
                        rw [MlKemV5SymEngine.disjointRange_iff] at hD1 hD2 ⊢
                        rcases hSW with hW | hW <;> simp [hW, MemW.bytes] at hD1 hD2 ⊢ <;> omega
                      simp [hD2, hD16, ih']
                    · have hD16 : MlKemV5BufSim.disjointRange o sw.bytes off 16 = false := by
                        rw [Bool.not_eq_true, Bool.eq_false_iff, ne_eq, MlKemV5SymEngine.disjointRange_iff] at hD2
                        rw [Bool.eq_false_iff, ne_eq, MlKemV5SymEngine.disjointRange_iff]
                        rw [MlKemV5SymEngine.disjointRange_iff] at hD1
                        rcases hSW with hW | hW <;> simp [hW, MemW.bytes] at hD1 hD2 ⊢ <;> omega
                      simp [hD2, hD16, ih']
                  · have hD16 : MlKemV5BufSim.disjointRange o sw.bytes off 16 = false := by
                      rw [Bool.not_eq_true, Bool.eq_false_iff, ne_eq, MlKemV5SymEngine.disjointRange_iff] at hD1
                      rw [Bool.eq_false_iff, ne_eq, MlKemV5SymEngine.disjointRange_iff]
                      rcases hSW with hW | hW <;> simp [hW, MemW.bytes] at hD1 ⊢ <;> omega
                    simp [hD1, hD16, ih']
            exact hGo eb.slots hTr.1.1
          rw [hDropEq] at hCl2
          change kgTrieEquiv (kgTrieClearSlot ((off + 8) >>> 3) (kgTrieClearSlot (off >>> 3) fb.slots))
            (MlKemV5SymEngine.dropOverlapSlots off 16 eb.slots)
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show (2 ^ 3 : Nat) = 8 from rfl]
          exact hCl2
  · cases hSt

private def stepKgFastOp (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (op : Op) (fe : KGChunkEnv ExtVal) (fb0 : KgFastBuf) (roBufs : List ExtBuf) :
    Option (KGChunkEnv ExtVal × KgFastBuf) :=
  match op with
  | .isaRaw id [v1, v2] =>
      let anyRaw :=
        if ecfg.allowAny then
          match arm64RawTable id with
          | some (_, _, retTys) => some (fe.pushList (List.replicate retTys.length .any), fb0)
          | none => none
        else none
      if Nat.beq id 835 && Nat.beq v1 v2 then
        match kgEnvGetFE fe v1 with
        | .val (.v128 x) => some (fe.push (.val (.v128 x)), fb0)
        | _ =>
            match MlKemV5SymEngine.extractExtVals [kgEnvGetFE fe v1, kgEnvGetFE fe v2] with
            | some vals => match evalMlKemRaw id vals with | some outs => some (fe.pushList (outs.map .val), fb0) | none => anyRaw
            | none => anyRaw
      else
        match MlKemV5SymEngine.extractExtVals [kgEnvGetFE fe v1, kgEnvGetFE fe v2] with
        | some vals => match evalMlKemRaw id vals with | some outs => some (fe.pushList (outs.map .val), fb0) | none => anyRaw
        | none => anyRaw
  | .isaRaw id argVars =>
      let anyRaw :=
        if ecfg.allowAny then
          match arm64RawTable id with
          | some (_, _, retTys) => some (fe.pushList (List.replicate retTys.length .any), fb0)
          | none => none
        else none
      match MlKemV5SymEngine.extractExtVals (argVars.map (kgEnvGetFE fe)) with
      | some vals => match evalMlKemRaw id vals with | some outs => some (fe.pushList (outs.map .val), fb0) | none => anyRaw
      | none => anyRaw
  | .pure (.bin .or .w32) [v1, v2] =>
      match kgEnvGetFE fe v1, kgEnvGetFE fe v2 with
      | .val (.int .w32 a), .val (.int .w32 b) =>
          if a == 0#32 then some (fe.push (.val (.int .w32 b)), fb0)
          else if b == 0#32 then some (fe.push (.val (.int .w32 a)), fb0)
          else (MlKemV5SymEngine.stepExtPure ecfg symMap allocaMap (.bin .or .w32) [kgEnvGetFE fe v1, kgEnvGetFE fe v2]).map fun ev => (fe.push ev, fb0)
      | _, _ => (MlKemV5SymEngine.stepExtPure ecfg symMap allocaMap (.bin .or .w32) [kgEnvGetFE fe v1, kgEnvGetFE fe v2]).map fun ev => (fe.push ev, fb0)
  | .pure (.select (.int w)) [vC, vT, vF] =>
      match kgEnvGetFE fe vC, kgEnvGetFE fe vT, kgEnvGetFE fe vF with
      | .val (.bool b), .val (.int w1 a), .val (.int w2 c) =>
          if h1 : w1 = w then if h2 : w2 = w then
            some (fe.push (.val (.int w (if b then h1 ▸ a else h2 ▸ c))), fb0)
          else (MlKemV5SymEngine.stepExtPure ecfg symMap allocaMap (.select (.int w)) [kgEnvGetFE fe vC, kgEnvGetFE fe vT, kgEnvGetFE fe vF]).map fun ev => (fe.push ev, fb0)
          else (MlKemV5SymEngine.stepExtPure ecfg symMap allocaMap (.select (.int w)) [kgEnvGetFE fe vC, kgEnvGetFE fe vT, kgEnvGetFE fe vF]).map fun ev => (fe.push ev, fb0)
      | _, _, _ => (MlKemV5SymEngine.stepExtPure ecfg symMap allocaMap (.select (.int w)) [kgEnvGetFE fe vC, kgEnvGetFE fe vT, kgEnvGetFE fe vF]).map fun ev => (fe.push ev, fb0)
  | .pure p argVars =>
      (MlKemV5SymEngine.stepExtPure ecfg symMap allocaMap p (argVars.map (kgEnvGetFE fe))).map fun ev => (fe.push ev, fb0)
  | .load w addrVar =>
      match kgEnvGetFE fe addrVar with
      | .ptr 0 off => (kgFastBufLoad ecfg.allowAny fb0 w off).map fun ev => (fe.push ev, fb0)
      | .ptr (i + 1) off =>
          (roBufs[i]?).bind fun eb =>
            (MlKemV5SymEngine.extBufLoad ecfg.allowAny eb w off).map fun ev => (fe.push ev, fb0)
      | _ => none
  | .store w addrVar valVar =>
      match kgEnvGetFE fe addrVar with
      | .ptr 0 off =>
          (kgFastBufStore fb0 w off (kgEnvGetFE fe valVar)).map fun fb0' => (fe, fb0')
      | _ => none
  | _ => none

private theorem stepKgFastOp_sound {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {op : Op} {fe fe' : KGChunkEnv ExtVal} {senv : List ExtVal}
    {fb0 fb0' : KgFastBuf} {eb0 : ExtBuf} {roBufs : List ExtBuf}
    (hE : fe.toList = senv) (hB : fb0.Equiv eb0)
    (hStep : stepKgFastOp ecfg symMap allocaMap op fe fb0 roBufs = some (fe', fb0')) :
    ∃ eb0', MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap op senv (eb0 :: roBufs) = some (fe'.toList, eb0' :: roBufs) ∧
      fb0'.Equiv eb0' := by
  have hMap : ∀ vs : List VarId, vs.map (kgEnvGetFE fe) = vs.map (extEnvGet senv) := fun vs =>
    List.map_congr_left fun v _ => kgEnvGetFE_eq hE v
  have hPureFb : ∀ p (argVars : List VarId),
      (MlKemV5SymEngine.stepExtPure ecfg symMap allocaMap p (argVars.map (kgEnvGetFE fe))).map (fun ev => (fe.push ev, fb0)) = some (fe', fb0') →
      ∃ eb0', MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap (.pure p argVars) senv (eb0 :: roBufs) = some (fe'.toList, eb0' :: roBufs) ∧
        fb0'.Equiv eb0' := by
    intro p argVars h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨ev, hP, rfl, rfl⟩
    rw [hMap] at hP
    exact ⟨eb0, by simp [MlKemV5SymEngine.stepExtOp, hP, KGChunkEnv.toList_push, hE], hB⟩
  have hRawFb : ∀ id (argVars : List VarId),
      (let anyRaw :=
        if ecfg.allowAny then
          match arm64RawTable id with
          | some (_, _, retTys) => some (fe.pushList (List.replicate retTys.length .any), fb0)
          | none => none
        else none
      match MlKemV5SymEngine.extractExtVals (argVars.map (kgEnvGetFE fe)) with
       | some vals => match evalMlKemRaw id vals with | some outs => some (fe.pushList (outs.map .val), fb0) | none => anyRaw
       | none => anyRaw) = some (fe', fb0') →
      ∃ eb0', MlKemV5SymEngine.stepExtOp ecfg symMap allocaMap (.isaRaw id argVars) senv (eb0 :: roBufs) = some (fe'.toList, eb0' :: roBufs) ∧
        fb0'.Equiv eb0' := by
    intro id argVars h
    rw [hMap] at h
    have hAny : (if ecfg.allowAny then
          match arm64RawTable id with
          | some (_, _, retTys) => some (fe.pushList (List.replicate retTys.length .any), fb0)
          | none => none
        else none) = some (fe', fb0') →
        ∃ eb0', (if ecfg.allowAny then
          match arm64RawTable id with
          | some (_, _, retTys) => some (List.replicate retTys.length .any ++ senv, eb0 :: roBufs)
          | none => none
        else none) = some (fe'.toList, eb0' :: roBufs) ∧ fb0'.Equiv eb0' := by
      intro hA0
      cases hA : ecfg.allowAny with
      | false => simp [hA] at hA0
      | true =>
          simp only [hA, ↓reduceIte] at hA0 ⊢
          cases hT : arm64RawTable id with
          | none => simp [hT] at hA0
          | some rt =>
              rcases rt with ⟨_, _, retTys⟩
              simp only [hT, Option.some.injEq, Prod.mk.injEq] at hA0 ⊢
              rcases hA0 with ⟨rfl, rfl⟩
              exact ⟨eb0, by simp [KGChunkEnv.toList_pushList, List.reverse_replicate, hE], hB⟩
    simp only [MlKemV5SymEngine.stepExtOp]
    cases hEx : MlKemV5SymEngine.extractExtVals (argVars.map (extEnvGet senv)) with
    | none => rw [hEx] at h; simp only; exact hAny h
    | some vals =>
        rw [hEx] at h; dsimp only at h; cases hR : evalMlKemRaw id vals with
        | none => rw [hR] at h; simp only [hR]; exact hAny h
        | some outs =>
            rw [hR] at h; cases h
            exact ⟨eb0, by simp [hR, KGChunkEnv.toList_pushList, hE, List.map_reverse], hB⟩
  cases op with
  | isaRaw id argVars =>
      rcases argVars with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩
      · exact hRawFb id [] hStep
      · exact hRawFb id [v1] hStep
      · dsimp only [stepKgFastOp] at hStep
        by_cases hCond : (Nat.beq id 835 && Nat.beq v1 v2) = true
        · simp only [hCond, ↓reduceIte] at hStep
          simp only [Bool.and_eq_true, Nat.beq_eq] at hCond; rcases hCond with ⟨rfl, rfl⟩
          cases hG : kgEnvGetFE fe v1 with
          | val v =>
              cases v with
              | v128 x =>
                  rw [hG] at hStep; cases hStep
                  have hG' : extEnvGet senv v1 = .val (.v128 x) := by rw [← kgEnvGetFE_eq hE v1, hG]
                  refine ⟨eb0, ?_, hB⟩
                  simp only [MlKemV5SymEngine.stepExtOp, List.map, hG', MlKemV5SymEngine.extractExtVals, Option.map_some]
                  rw [show evalMlKemRaw 835 [.v128 x, .v128 x] = some [.v128 (x ||| x)] from rfl]
                  simp [BitVec.or_self, KGChunkEnv.toList_push, hE]
              | _ => rw [hG] at hStep; exact hRawFb 835 [v1, v1] (by simpa [List.map, hG] using hStep)
          | _ => rw [hG] at hStep; exact hRawFb 835 [v1, v1] (by simpa [List.map, hG] using hStep)
        · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hStep
          exact hRawFb id [v1, v2] (by simpa [List.map] using hStep)
      · exact hRawFb id _ hStep
  | pure p argVars =>
      cases p with
      | bin bop bw =>
          cases bop <;> try exact hPureFb _ argVars hStep
          cases bw <;> try exact hPureFb _ argVars hStep
          match argVars with
          | [v1, v2] =>
              dsimp only [stepKgFastOp] at hStep
              cases h1 : kgEnvGetFE fe v1 <;> rw [h1] at hStep <;> try exact hPureFb _ [v1, v2] (by simpa [List.map, h1] using hStep)
              rename_i v1v; cases v1v <;> try exact hPureFb _ [v1, v2] (by simpa [List.map, h1] using hStep)
              rename_i w1 a; cases w1 <;> try exact hPureFb _ [v1, v2] (by simpa [List.map, h1] using hStep)
              cases h2 : kgEnvGetFE fe v2 <;> rw [h2] at hStep <;> try exact hPureFb _ [v1, v2] (by simpa [List.map, h1, h2] using hStep)
              rename_i v2v; cases v2v <;> try exact hPureFb _ [v1, v2] (by simpa [List.map, h1, h2] using hStep)
              rename_i w2 b; cases w2 <;> try exact hPureFb _ [v1, v2] (by simpa [List.map, h1, h2] using hStep)
              dsimp only at hStep
              have h1' : extEnvGet senv v1 = .val (.int .w32 a) := by rw [← kgEnvGetFE_eq hE v1, h1]
              have h2' : extEnvGet senv v2 = .val (.int .w32 b) := by rw [← kgEnvGetFE_eq hE v2, h2]
              by_cases ha : a = 0#32
              · subst ha; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨rfl, rfl⟩
                refine ⟨eb0, ?_, hB⟩
                simp only [MlKemV5SymEngine.stepExtOp, MlKemV5SymEngine.stepExtPure, MlKemV5SymEngine.stepExtPureFallback,
                  List.map, h1', h2', MlKemV5SymEngine.extractExtVals, Option.map_some]
                rw [show evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .or .w32)
                    [.int .w32 0#32, .int .w32 b] = .int .w32 (0#32 ||| b) from rfl, BitVec.zero_or]
                simp [KGChunkEnv.toList_push, hE]
              · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte] at hStep
                by_cases hb : b = 0#32
                · subst hb; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨rfl, rfl⟩
                  refine ⟨eb0, ?_, hB⟩
                  simp only [MlKemV5SymEngine.stepExtOp, MlKemV5SymEngine.stepExtPure, MlKemV5SymEngine.stepExtPureFallback,
                    List.map, h1', h2', MlKemV5SymEngine.extractExtVals, Option.map_some]
                  rw [show evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.bin .or .w32)
                      [.int .w32 a, .int .w32 0#32] = .int .w32 (a ||| 0#32) from rfl, BitVec.or_zero]
                  simp [KGChunkEnv.toList_push, hE]
                · simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte] at hStep
                  exact hPureFb _ [v1, v2] (by simpa [List.map, h1, h2] using hStep)
          | [] | [_] | _ :: _ :: _ :: _ => exact hPureFb _ _ hStep
      | select ty =>
          cases ty <;> try exact hPureFb _ argVars hStep
          rename_i w
          match argVars with
          | [vC, vT, vF] =>
              dsimp only [stepKgFastOp] at hStep
              cases hC : kgEnvGetFE fe vC <;> rw [hC] at hStep <;> try exact hPureFb _ [vC, vT, vF] (by simpa [List.map, hC] using hStep)
              rename_i vCv; cases vCv <;> try exact hPureFb _ [vC, vT, vF] (by simpa [List.map, hC] using hStep)
              rename_i b
              cases hT : kgEnvGetFE fe vT <;> rw [hT] at hStep <;> try exact hPureFb _ [vC, vT, vF] (by simpa [List.map, hC, hT] using hStep)
              rename_i vTv; cases vTv <;> try exact hPureFb _ [vC, vT, vF] (by simpa [List.map, hC, hT] using hStep)
              rename_i w1 a
              cases hF : kgEnvGetFE fe vF <;> rw [hF] at hStep <;> try exact hPureFb _ [vC, vT, vF] (by simpa [List.map, hC, hT, hF] using hStep)
              rename_i vFv; cases vFv <;> try exact hPureFb _ [vC, vT, vF] (by simpa [List.map, hC, hT, hF] using hStep)
              rename_i w2 c
              dsimp only at hStep
              by_cases h1 : w1 = w
              · subst h1
                by_cases h2 : w2 = w1
                · subst h2
                  simp only [dite_true, Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨rfl, rfl⟩
                  have hC' : extEnvGet senv vC = .val (.bool b) := by rw [← kgEnvGetFE_eq hE vC, hC]
                  have hT' : extEnvGet senv vT = .val (.int w2 a) := by rw [← kgEnvGetFE_eq hE vT, hT]
                  have hF' : extEnvGet senv vF = .val (.int w2 c) := by rw [← kgEnvGetFE_eq hE vF, hF]
                  refine ⟨eb0, ?_, hB⟩
                  simp only [MlKemV5SymEngine.stepExtOp, MlKemV5SymEngine.stepExtPure, MlKemV5SymEngine.stepExtPureFallback,
                    List.map, hC', hT', hF', MlKemV5SymEngine.extractExtVals, Option.map_some]
                  cases b <;> simp [evalCorePureOp, argAt, Val.asBool, KGChunkEnv.toList_push, hE]
                · simp only [dite_true, h2, dite_false] at hStep
                  exact hPureFb _ [vC, vT, vF] (by simpa [List.map, hC, hT, hF] using hStep)
              · simp only [h1, dite_false] at hStep
                exact hPureFb _ [vC, vT, vF] (by simpa [List.map, hC, hT, hF] using hStep)
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact hPureFb _ _ hStep
      | _ => exact hPureFb _ argVars hStep
  | load w addrVar =>
      simp only [stepKgFastOp, kgEnvGetFE_eq hE] at hStep
      cases hG : extEnvGet senv addrVar with
      | ptr bi off =>
          rw [hG] at hStep
          cases bi with
          | zero =>
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hStep
              rcases hStep with ⟨ev, hLd, rfl, rfl⟩
              rw [kgFastBufLoad_eq hB] at hLd
              exact ⟨eb0, by simp [MlKemV5SymEngine.stepExtOp, hG, hLd, KGChunkEnv.toList_push, hE], hB⟩
          | succ i =>
              simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hStep
              rcases hStep with ⟨eb, hGet, ev, hLd, rfl, rfl⟩
              exact ⟨eb0, by simp [MlKemV5SymEngine.stepExtOp, hG, hGet, hLd, KGChunkEnv.toList_push, hE], hB⟩
      | _ => rw [hG] at hStep; cases hStep
  | store w addrVar valVar =>
      simp only [stepKgFastOp, kgEnvGetFE_eq hE] at hStep
      cases hG : extEnvGet senv addrVar with
      | ptr bi off =>
          rw [hG] at hStep
          cases bi with
          | zero =>
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hStep
              rcases hStep with ⟨fb1, hSt, rfl, rfl⟩
              obtain ⟨eb1, hEbSt, hEq1⟩ := kgFastBufStore_equiv hB hSt
              exact ⟨eb1, by simp [MlKemV5SymEngine.stepExtOp, hG, hEbSt, hE], hEq1⟩
          | succ _ => cases hStep
      | _ => rw [hG] at hStep; cases hStep
  | _ => cases hStep

private def stepKgFastOps (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal) :
    List Op → KGChunkEnv ExtVal → KgFastBuf → List ExtBuf → Option (KGChunkEnv ExtVal × KgFastBuf)
  | [], fe, fb0, _ => some (fe, fb0)
  | op :: rest, fe, fb0, roBufs =>
      match stepKgFastOp ecfg symMap allocaMap op fe fb0 roBufs with
      | none => none
      | some (fe', fb0') =>
          strictKGFE fe' fun fe'' => stepKgFastOps ecfg symMap allocaMap rest fe'' fb0' roBufs

private theorem stepKgFastOps_sound {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal} :
    ∀ (ops : List Op) {fe fe' : KGChunkEnv ExtVal} {senv : List ExtVal}
      {fb0 fb0' : KgFastBuf} {eb0 : ExtBuf} {roBufs : List ExtBuf},
      fe.toList = senv → fb0.Equiv eb0 →
      stepKgFastOps ecfg symMap allocaMap ops fe fb0 roBufs = some (fe', fb0') →
      ∃ eb0', MlKemV5SymEngine.stepExtOps ecfg symMap allocaMap ops senv (eb0 :: roBufs) = some (fe'.toList, eb0' :: roBufs) ∧
        fb0'.Equiv eb0'
  | [], _, _, _, _, _, eb0, _, hE, hB, hStep => by
      cases hStep; exact ⟨eb0, by simp [MlKemV5SymEngine.stepExtOps, hE], hB⟩
  | op :: rest, fe, fe', senv, fb0, fb0', eb0, roBufs, hE, hB, hStep => by
      unfold stepKgFastOps at hStep
      cases h1 : stepKgFastOp ecfg symMap allocaMap op fe fb0 roBufs with
      | none => rw [h1] at hStep; cases hStep
      | some p =>
          rcases p with ⟨fe1, fb1⟩
          rw [h1] at hStep; dsimp only at hStep; rw [strictKGFE_eq] at hStep
          obtain ⟨eb1, hEb1, hEq1⟩ := stepKgFastOp_sound hE hB h1
          obtain ⟨eb2, hEb2, hEq2⟩ := stepKgFastOps_sound rest rfl hEq1 hStep
          exact ⟨eb2, by simp [MlKemV5SymEngine.stepExtOps, hEb1, hEb2], hEq2⟩

private def stepKgFastBr (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (blk : V4Block) (sargs : List ExtVal) (fb0 : KgFastBuf) (roBufs : List ExtBuf) :
    Option (BlockId × List ExtVal × KgFastBuf) :=
  match blk.term with
  | .br nb na =>
      match stepKgFastOps ecfg symMap allocaMap blk.ops (KGChunkEnv.ofArgs sargs) fb0 roBufs with
      | none => none
      | some (fe', fb0') => some (nb, forceExtValList (na.map (kgEnvGetFE fe')), fb0')
  | _ => none

private theorem stepKgFastBr_sound {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {blk : V4Block} {sargs ns : List ExtVal} {nb : BlockId}
    {fb0 fb0' : KgFastBuf} {eb0 : ExtBuf} {roBufs : List ExtBuf}
    (hB : fb0.Equiv eb0)
    (hStep : stepKgFastBr ecfg symMap allocaMap blk sargs fb0 roBufs = some (nb, ns, fb0')) :
    ∃ eb0', stepExtBr ecfg symMap allocaMap blk sargs (eb0 :: roBufs) = some (nb, ns, eb0' :: roBufs) ∧
      fb0'.Equiv eb0' := by
  unfold stepKgFastBr at hStep
  cases hT : blk.term <;> rw [hT] at hStep <;> try cases hStep
  rename_i nb' na
  cases hOps : stepKgFastOps ecfg symMap allocaMap blk.ops (KGChunkEnv.ofArgs sargs) fb0 roBufs with
  | none => rw [hOps] at hStep; cases hStep
  | some p =>
      rcases p with ⟨fe', fb1⟩
      rw [hOps] at hStep; simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl⟩
      obtain ⟨eb1, hEb1, hEq1⟩ := stepKgFastOps_sound blk.ops (KGChunkEnv.toList_ofArgs sargs) hB hOps
      have hMap : na.map (kgEnvGetFE fe') = na.map (extEnvGet fe'.toList) :=
        List.map_congr_left fun v _ => kgEnvGetFE_eq rfl v
      refine ⟨eb1, ?_, hEq1⟩
      simp only [stepExtBr, hT, MlKemV5SymEngine.stepExtOpsFast_eq, hEb1,
        strictExtValList_id, strictExtBufs_id, forceExtValList_eq, hMap]

private def stepKgFastCondBr (ecfg : ExtCfg)
    (symMap : SymId → Int → Option ExtVal) (allocaMap : AllocaId → Int → Option ExtVal)
    (blk : V4Block) (sargs : List ExtVal) (fb0 : KgFastBuf) (roBufs : List ExtBuf) :
    Option (ExtVal × BlockId × List ExtVal × BlockId × List ExtVal × KgFastBuf) :=
  match blk.term with
  | .condBr cv tb ta eb ea =>
      match stepKgFastOps ecfg symMap allocaMap blk.ops (KGChunkEnv.ofArgs sargs) fb0 roBufs with
      | none => none
      | some (fe', fb0') =>
          some (kgEnvGetFE fe' cv, tb, forceExtValList (ta.map (kgEnvGetFE fe')),
                eb, forceExtValList (ea.map (kgEnvGetFE fe')), fb0')
  | _ => none

private theorem stepKgFastCondBr_sound {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {blk : V4Block} {sargs ts fs : List ExtVal} {cv : ExtVal} {tb fb : BlockId}
    {fb0 fb0' : KgFastBuf} {eb0 : ExtBuf} {roBufs : List ExtBuf}
    (hB : fb0.Equiv eb0)
    (hStep : stepKgFastCondBr ecfg symMap allocaMap blk sargs fb0 roBufs = some (cv, tb, ts, fb, fs, fb0')) :
    ∃ eb0', stepExtCondBr ecfg symMap allocaMap blk sargs (eb0 :: roBufs) = some (cv, tb, ts, fb, fs, eb0' :: roBufs) ∧
      fb0'.Equiv eb0' := by
  unfold stepKgFastCondBr at hStep
  cases hT : blk.term <;> rw [hT] at hStep <;> try cases hStep
  rename_i cv' tb' ta eb' ea
  cases hOps : stepKgFastOps ecfg symMap allocaMap blk.ops (KGChunkEnv.ofArgs sargs) fb0 roBufs with
  | none => rw [hOps] at hStep; cases hStep
  | some p =>
      rcases p with ⟨fe', fb1⟩
      rw [hOps] at hStep; simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨eb1, hEb1, hEq1⟩ := stepKgFastOps_sound blk.ops (KGChunkEnv.toList_ofArgs sargs) hB hOps
      have hCv : kgEnvGetFE fe' cv' = extEnvGet fe'.toList cv' := kgEnvGetFE_eq rfl cv'
      have hMapT : ta.map (kgEnvGetFE fe') = ta.map (extEnvGet fe'.toList) :=
        List.map_congr_left fun v _ => kgEnvGetFE_eq rfl v
      have hMapE : ea.map (kgEnvGetFE fe') = ea.map (extEnvGet fe'.toList) :=
        List.map_congr_left fun v _ => kgEnvGetFE_eq rfl v
      refine ⟨eb1, ?_, hEq1⟩
      simp only [stepExtCondBr, hT, MlKemV5SymEngine.stepExtOpsFast_eq, hEb1,
        strictExtVal_id, strictExtValList_id, strictExtBufs_id, forceExtValList_eq, hCv, hMapT, hMapE]

private def runKgFastPath :
    List (Option Bool) → BlockId → List ExtVal → KgFastBuf → List ExtBuf →
    Option (BlockId × List ExtVal × KgFastBuf × List (ExtVal × Bool))
  | [], b, sargs, fb0, _ => some (b, sargs, fb0, [])
  | none :: rest, b, sargs, fb0, roBufs =>
      (mlkemV5KyberKg_l1.blocks[b]?).bind fun blk =>
        (stepKgFastBr kgExtCfgAny kgSymMap kgAllocaMap blk sargs fb0 roBufs).bind fun (nb, ns, fb1) =>
          runKgFastPath rest nb ns fb1 roBufs
  | some takeTrue :: rest, b, sargs, fb0, roBufs =>
      (mlkemV5KyberKg_l1.blocks[b]?).bind fun blk =>
        (stepKgFastCondBr kgExtCfgAny kgSymMap kgAllocaMap blk sargs fb0 roBufs).bind fun (cv, tb, ts, fb, fs, fb1) =>
          let (nb, ns) := if takeTrue then (tb, ts) else (fb, fs)
          (runKgFastPath rest nb ns fb1 roBufs).map fun (bEnd, sEnd, fbEnd, cs) =>
            (bEnd, sEnd, fbEnd, (cv, takeTrue) :: cs)

private theorem runKgFastPath_sound :
    ∀ (path : List (Option Bool)) {b bEnd : BlockId} {sargs sEnd : List ExtVal}
      {fb0 fbEnd : KgFastBuf} {eb0 : ExtBuf} {roBufs : List ExtBuf} {conds : List (ExtVal × Bool)},
      fb0.Equiv eb0 →
      runKgFastPath path b sargs fb0 roBufs = some (bEnd, sEnd, fbEnd, conds) →
      ∃ ebEnd, runKgExtPath mlkemV5KyberKg_l1 path b sargs (eb0 :: roBufs) = some (bEnd, sEnd, ebEnd :: roBufs, conds) ∧
        fbEnd.Equiv ebEnd
  | [], _, _, _, _, _, _, eb0, _, _, hB, hRun => by
      cases hRun; exact ⟨eb0, rfl, hB⟩
  | none :: rest, b, bEnd, sargs, sEnd, fb0, fbEnd, eb0, roBufs, conds, hB, hRun => by
      simp only [runKgFastPath, Option.bind_eq_some_iff] at hRun
      rcases hRun with ⟨blk, hBlk, ⟨nb, ns, fb1⟩, hBr, hRest⟩
      obtain ⟨eb1, hEbBr, hEq1⟩ := stepKgFastBr_sound hB hBr
      obtain ⟨ebEnd, hEbRest, hEqEnd⟩ := runKgFastPath_sound rest hEq1 hRest
      refine ⟨ebEnd, ?_, hEqEnd⟩
      simp only [runKgExtPath, hBlk, Option.bind_some, stepKgExtBr_eq, hEbBr, hEbRest]
  | some takeTrue :: rest, b, bEnd, sargs, sEnd, fb0, fbEnd, eb0, roBufs, conds, hB, hRun => by
      simp only [runKgFastPath, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hRun
      rcases hRun with ⟨blk, hBlk, ⟨cv, tb, ts, fb, fs, fb1⟩, hCBr, ⟨bEnd', sEnd', fbEnd', cs⟩, hRest, hEq⟩
      cases hEq
      obtain ⟨eb1, hEbCBr, hEq1⟩ := stepKgFastCondBr_sound hB hCBr
      obtain ⟨ebEnd, hEbRest, hEqEnd⟩ := runKgFastPath_sound rest hEq1 hRest
      refine ⟨ebEnd, ?_, hEqEnd⟩
      simp only [runKgExtPath, hBlk, Option.bind_some, stepKgExtCondBr_eq, hEbCBr, hEbRest, Option.map_some]

private def kgInitSlotsAux : List (Nat × MemW × ExtVal) → KgSlotsTrie → Option KgSlotsTrie
  | [], tr => some tr
  | (o, w, sv) :: rest, tr =>
      if Nat.beq (Nat.land o 7) 0 && (kgMemWEq w .w64 || kgMemWEq w .w128) then
        let tr' := kgTrieStore o w sv tr
        MlKemV5RejKeccak.forceTrie tr' fun tr'' => kgInitSlotsAux rest tr''
      else none

private def kgInitListAux : List (Nat × MemW × ExtVal) → List (Nat × MemW × ExtVal) → List (Nat × MemW × ExtVal)
  | [], acc => acc
  | (o, w, sv) :: rest, acc => kgInitListAux rest ((o, w, sv) :: MlKemV5SymEngine.dropOverlapSlots o w.bytes acc)

private theorem kgInitListAux_subset :
    ∀ (xs acc : List (Nat × MemW × ExtVal)) (s : Nat × MemW × ExtVal),
      s ∈ kgInitListAux xs acc → s ∈ xs ∨ s ∈ acc
  | [], acc, _, h => Or.inr h
  | (o, w, sv) :: rest, acc, s, h => by
      rcases kgInitListAux_subset rest _ s h with hInR | hInA
      · exact Or.inl (List.mem_cons_of_mem _ hInR)
      · rcases List.mem_cons.mp hInA with rfl | hInD
        · exact Or.inl List.mem_cons_self
        · exact Or.inr ((kg_mem_dropOverlapSlots o w.bytes acc s).mp hInD).1

private theorem kgInitSlotsAux_equiv :
    ∀ (xs : List (Nat × MemW × ExtVal)) {tr tr' : KgSlotsTrie} {acc : List (Nat × MemW × ExtVal)},
      kgTrieEquiv tr acc → kgInitSlotsAux xs tr = some tr' →
      kgTrieEquiv tr' (kgInitListAux xs acc)
  | [], _, _, _, hEq, h => by cases h; exact hEq
  | (o, w, sv) :: rest, tr, tr', acc, hEq, h => by
      unfold kgInitSlotsAux at h
      split at h
      · rename_i hC
        simp only [Bool.and_eq_true, Nat.beq_eq, kg_land7_eq_mod8, Bool.or_eq_true, kgMemWEq_eq, beq_iff_eq] at hC
        rw [kgForceTrie_eq] at h
        exact kgInitSlotsAux_equiv rest (kgTrieStore_equiv hEq hC.1 hC.2 sv) h
      · cases h

private def mkKgFastBuf (ab0 : BitVec 64) (inCh16 : Option (Nat → BitVec 128))
    (inC16 : List (Nat × BitVec 128)) (inC8 : List (Nat × ExtVal)) (stack : List (BitVec 8)) : Option KgFastBuf :=
  let raw := inC16.map (fun p => (p.1, .w128, .val (.v128 p.2))) ++ inC8.map (fun p => (p.1, .w64, p.2))
  (kgInitSlotsAux raw.reverse .empty).map fun tr =>
    { base := ab0, len := 25440, dq := .full, constBytes := some stack, readConst := false,
      chunk16 := inCh16, slots := tr, clobbered := [] }

private def kgPathEval (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (path : List (Option Bool)) (bStart : BlockId)
    (sargs sargsOut : List ExtVal) (inCh16 : Option (Nat → BitVec 128))
    (inC16 : List (Nat × BitVec 128)) (inC8 : List (Nat × ExtVal))
    (wrBoxes : List (Nat × Nat))
    (outC16 : List (Nat × BitVec 128)) (outC8 : List (Nat × ExtVal))
    (stack : List (BitVec 8)) :=
  match mkKgFastBuf ab0 inCh16 inC16 inC8 stack with
  | none => none
  | some fb0 =>
      match runKgFastPath path bStart sargs fb0 (kgRoExtBufs envCtx) with
      | some (bEnd', sargs', fb0', conds) =>
          some (bEnd', sargs', kgRoExtBufs envCtx, fb0'.base, fb0'.len, fb0'.dq, fb0'.constBytes,
                clobInBoxes fb0'.clobbered wrBoxes,
                extEnvAllExact sargs, extEnvAllExact sargsOut,
                outC8.all (fun (p : Nat × ExtVal) => MlKemV5SymEngine.extValMatchesWidth .w64 p.2),
                outC16.map (fun (p : Nat × BitVec 128) => kgTrieLookup p.1 .w128 fb0'.slots),
                outC8.map (fun (p : Nat × ExtVal) => kgTrieLookup p.1 .w64 fb0'.slots),
                conds)
      | none => none

private structure KgPathOk (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (path : List (Option Bool)) (bStart bEnd : BlockId)
    (sargs sargsOut : List ExtVal) (inCh16 : Option (Nat → BitVec 128))
    (inC16 : List (Nat × BitVec 128)) (inC8 : List (Nat × ExtVal))
    (wrBoxes : List (Nat × Nat))
    (outC16 : List (Nat × BitVec 128)) (outC8 : List (Nat × ExtVal))
    (expConds : List (Bool × Bool)) (stack : List (BitVec 8)) : Prop where
  ok : kgPathEval ab0 envCtx path bStart sargs sargsOut inCh16 inC16 inC8 wrBoxes outC16 outC8 stack =
    some (bEnd, sargsOut, kgRoExtBufs envCtx, ab0, 25440, .full, some stack,
          true, true, true, true,
          outC16.map (fun p => some (.val (.v128 p.2))),
          outC8.map (fun p => some p.2),
          expConds.map (fun p => (.val (.bool p.1), p.2)))

private theorem bufReaches_kgPath
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {path : List (Option Bool)} {bStart bEnd : BlockId}
    {sargs sargsOut : List ExtVal} {inCh16 : Option (Nat → BitVec 128)}
    {inC16 : List (Nat × BitVec 128)} {inC8 : List (Nat × ExtVal)}
    {wrBoxes : List (Nat × Nat)}
    {outC16 : List (Nat × BitVec 128)} {outC8 : List (Nat × ExtVal)}
    {expConds : List (Bool × Bool)} {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 25440)
    (hOkP : KgPathOk (ab 0) envCtx path bStart bEnd sargs sargsOut inCh16 inC16 inC8 wrBoxes outC16 outC8 expConds stack)
    (hInCh : ∀ f k, inCh16 = some f → 16 * k + 16 ≤ 25440 →
      (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k)))
    (hIn16 : SpillsMatch stack inC16)
    (hIn8 : Cache8Match (kgBasesFn (ab 0) envCtx) stack inC8)
    (hConds : ∀ p ∈ expConds, p.1 = p.2)
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint wrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' outC16 →
      Cache8Match (kgBasesFn (ab 0) envCtx) stack' outC8 →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bEnd
        (sargsOut.map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) rs
        (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bStart
      (sargs.map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) rs
      (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  have hOk := hOkP.ok
  unfold kgPathEval at hOk
  cases hMk : mkKgFastBuf (ab 0) inCh16 inC16 inC8 stack with
  | none => rw [hMk] at hOk; cases hOk
  | some fb0 =>
      rw [hMk] at hOk; dsimp only at hOk
      cases hRunF : runKgFastPath path bStart sargs fb0 (kgRoExtBufs envCtx) with
      | none => rw [hRunF] at hOk; cases hOk
      | some p =>
          rcases p with ⟨bEnd', sargs', fb0', conds⟩
          rw [hRunF] at hOk
          simp only [Option.some.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨rfl, rfl, _, hBase0', hLen0', hDq0', hCb0', hClob, hEx0, hExOut, hW64, hOut16Eq, hOut8Eq, hCondsEq⟩
          unfold mkKgFastBuf at hMk
          simp only [Option.map_eq_some_iff] at hMk
          rcases hMk with ⟨tr0, hInitTr, rfl⟩
          let raw := inC16.map (fun p => (p.1, MemW.w128, ExtVal.val (.v128 p.2))) ++ inC8.map (fun p => (p.1, MemW.w64, p.2))
          let eb0Init : ExtBuf :=
            { base := ab 0, len := 25440, dq := .full, constBytes := some stack, readConst := false,
              chunk16 := inCh16, slots := kgInitListAux raw.reverse [], clobbered := [] }
          have hTr0Eq : kgTrieEquiv tr0 (kgInitListAux raw.reverse []) :=
            kgInitSlotsAux_equiv raw.reverse
              (And.intro (And.intro (fun _ h => (nomatch h)) (fun _ h => (nomatch h)))
                (fun _ _ => by simp [MlKemV5SymEngine.NatTrie.get?])) hInitTr
          let fb0Init : KgFastBuf :=
            { base := ab 0, len := 25440, dq := .full, constBytes := some stack,
              readConst := false, chunk16 := inCh16, slots := tr0, clobbered := [] }
          have hFb0Eq : KgFastBuf.Equiv fb0Init eb0Init :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hTr0Eq⟩
          obtain ⟨eb0', hRun, hFbEndEq⟩ := runKgFastPath_sound path hFb0Eq hRunF
          have hM0Init : ExtBufsMatch (kgBasesFn (ab 0) envCtx) (eb0Init :: kgRoExtBufs envCtx)
              (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) := by
            have hOrig := mkKgExtBufs_matches (ab 0) envCtx inCh16 inC16 inC8 hLen hInCh hIn16 hIn8
            rcases MlKemV5SymEngine.extBufsMatch_cons_elim hOrig with ⟨c0, roM, hEqM, hM0, hMRo⟩
            cases hEqM
            refine MlKemV5SymEngine.extBufsMatch_cons ?_ hMRo
            rcases hM0 with ⟨bs, hC0, hL0, hB0, hCb0, hCh0, hSl0⟩
            refine ⟨bs, hC0, hL0, hB0, hCb0, hCh0, fun off w ev hMem => ?_⟩
            rcases kgInitListAux_subset raw.reverse [] (off, w, ev) hMem with hInRev | hNil
            · exact hSl0 off w ev (List.mem_reverse.mp hInRev)
            · cases hNil
          have hBases0 : ∀ i eb, (eb0Init :: kgRoExtBufs envCtx)[i]? = some eb → eb.base = kgBasesFn (ab 0) envCtx i :=
            kgBasesFn_agree_with_ro (ab 0) envCtx _ rfl
          rcases hFbEndEq with ⟨hEB, hEL, hEDq, hECb, _, _, hECl, hETr⟩
          rw [hEB] at hBase0'; rw [hEL] at hLen0'; rw [hEDq] at hDq0'; rw [hECb] at hCb0'; rw [hECl] at hClob
          have hOut16Eq' : outC16.map (fun (p : Nat × BitVec 128) => lookupSlot p.1 .w128 eb0'.slots) =
              outC16.map (fun p => some (.val (.v128 p.2))) := by
            rw [← hOut16Eq]; exact List.map_congr_left fun p _ => (kgTrieLookup_eq hETr p.1 .w128).symm
          have hOut8Eq' : outC8.map (fun (p : Nat × ExtVal) => lookupSlot p.1 .w64 eb0'.slots) =
              outC8.map (fun p => some p.2) := by
            rw [← hOut8Eq]; exact List.map_congr_left fun p _ => (kgTrieLookup_eq hETr p.1 .w64).symm
          refine bufReaches_of_runKgExtPath hAlign path bStart bEnd' sargs sargs' _ _ _ conds _
            hBases0 hRun ?_
            (MlKemV5SymEngine.extEnvMatches_map_eval hEx0) hM0Init ?_
          · intro q hq v hv
            rw [hCondsEq] at hq
            rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
            cases hv; exact congrArg Val.bool (hConds r hr)
          · intro argsEnd m' hArgsEnd hM'
            rcases kgExtBufsMatch_ro_tail hBase0' hDq0' hM' with ⟨stack', rfl, hM0'⟩
            have hLen' : stack'.length = 25440 := by
              rcases hM0' with ⟨_, hC, hL, _⟩; injection hC with _ _ hBsEq; subst hBsEq; omega
            have hPres' : ∀ lo n, allDisjoint wrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n :=
              fun lo n hD => hM0'.get_untouched hCb0' (allDisjoint_of_clobInBoxes hClob hD)
            rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval hExOut hArgsEnd]
            exact hCont stack' hLen' hPres'
              (spillsMatch_of_lookupSlot_eq hM0' hLen' hOut16Eq')
              (cache8Match_of_lookupSlot_eq hM0' hLen' hW64 hOut8Eq')

/-- Step a straight-line segment of `ops` inside `wpOps` via `stepExtOpsFast`, preserving `RoCtx` and `F`. -/
private theorem wpOps_kgExt_seg
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {F : SepProp} {ecfg : ExtCfg}
    {ops rest : List Op} {senv senv' : List ExtVal} {env : List Val}
    {inC16 : List (Nat × BitVec 128)} {inC8 : List (Nat × ExtVal)}
    {eb0' : ExtBuf} {stack : List (BitVec 8)} {k : List Val → SepProp}
    (hAlign : (ab 0).toNat % 16 = 0) (hLen : stack.length = 25440)
    (hIn16 : SpillsMatch stack inC16) (hIn8 : Cache8Match (kgBasesFn (ab 0) envCtx) stack inC8)
    (hEnv : ExtEnvMatches (kgBasesFn (ab 0) envCtx) senv env)
    (hStep : stepKgExtOps ecfg kgSymMap kgAllocaMap ops senv
      (mkKgExtBuf (ab 0) none inC16 inC8 stack :: kgRoExtBufs envCtx) = some (senv', eb0' :: kgRoExtBufs envCtx))
    (hBase0' : eb0'.base = ab 0) (hLen0' : eb0'.len = 25440) (hDq0' : eb0'.dq = .full)
    (hCb0' : eb0'.constBytes = some stack)
    (hCont : ∀ env' stack',
      ExtEnvMatches (kgBasesFn (ab 0) envCtx) senv' env' →
      stack'.length = 25440 →
      (∀ lo n, allDisjoint eb0'.clobbered lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      eb0'.Matches (kgBasesFn (ab 0) envCtx) (.init (ab 0) .full stack') →
      (ptsTo (ab 0) .full stack' ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest env' k) :
    (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (ops ++ rest) env k := by
  rw [stepKgExtOps_eq] at hStep
  refine AtomSep.Entails.trans (by sep_perm :
    (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
    (ptsTo (ab 0) .full stack ∗ KyberKgSampleRoCtx envCtx) ∗ F) ?_
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (interpBufMem_with_ro (ab 0) envCtx stack)) ?_
  refine MlKemV5SymEngine.wpOps_of_stepExtOpsFast_rel (bases := kgBasesFn (ab 0) envCtx)
    (fun _ => hAlign) (kgBasesFn_agree_with_ro (ab 0) envCtx _ rfl)
    (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx)
    hStep hEnv (mkKgExtBufs_matches (ab 0) envCtx none inC16 inC8 hLen (fun _ _ h => nomatch h) hIn16 hIn8)
    fun env' m' hEnv' hM' => ?_
  rcases kgExtBufsMatch_ro_tail hBase0' hDq0' hM' with ⟨stack', rfl, hM0'⟩
  have hLen' : stack'.length = 25440 := by rcases hM0' with ⟨_, hC, hL, _⟩; injection hC with _ _ hBsEq; subst hBsEq; omega
  have hPres' : ∀ lo n, allDisjoint eb0'.clobbered lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n :=
    fun lo n hD => hM0'.get_untouched hCb0' hD
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (interpBufMem_with_ro_inv (ab 0) envCtx stack')) ?_
  refine AtomSep.Entails.trans (by sep_perm :
    (ptsTo (ab 0) .full stack' ∗ KyberKgSampleRoCtx envCtx) ∗ F ⊢
    ptsTo (ab 0) .full stack' ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ?_
  exact hCont env' stack' hEnv' hLen' hPres' hM0'

/-! ### 2C. Full-Stack `memset` & `memcpy` Call Helpers via `MlKemV5SymEngine` -/

private theorem ptsTo_bupd_uninit (base : BitVec 64) (bs : List (BitVec 8)) (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs ⊢ |==> ptsToUninit base bs.length := by
  have h := MlKemV5SymEngine.interpStackSegs_to_uninit base (lo := 0) (hi := bs.length)
    (segs := [.init 0 bs.length bs]) ⟨rfl, rfl, hBnd, by simp [MlKemV5SymEngine.segsContig]⟩ hBnd
  simpa [MlKemV5SymEngine.interpStackSegs, MlKemV5SymEngine.StackSeg.interp, AtomSep.sepConj_emp] using h

private theorem wpOps_call_memset_full
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {R : SepProp}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {stack : List (BitVec 8)} {lo n : Nat}
    (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hMemset : KyberKgSampleMemsetOk envCtx)
    (hLen : stack.length = 25440) (hn : n ≤ 10240) (hFit : lo + n ≤ 25440)
    (hArgs : envGetList env argVars =
      [.int .w64 (ab 0 + BitVec.ofNat 64 lo), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)])
    (hCont : ∀ retVal : Val,
      (ptsTo (ab 0) .full (updateBytes stack lo (List.replicate n 0#8)) ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (retVal :: env) k) :
    (ptsTo (ab 0) .full stack ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k := by
  rcases hMemset n hn with ⟨spec, hCall, hPre, hPost⟩
  have hDstBnd := MlKemV5SymEngine.bv64_add_toNat_le hBase hFit
  have hSlLen : ((stack.drop lo).take n).length = n := by simp [hLen]; omega
  refine MlKemV5SymEngine.wpOps_cons_call_arm64 spec hCall
    (F := (ptsTo (ab 0) .full (stack.take lo) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (lo + n)) .full (stack.drop (lo + n))) ∗ R) ?_ ?_
  · rw [MlKemV5SymEngine.ptsTo_split_slice (off := lo) (len := n) (by omega) (by omega), hArgs]
    refine AtomSep.Entails.trans (by sep_perm :
      ((ptsTo (ab 0) .full (stack.take lo) ∗ ptsTo (ab 0 + BitVec.ofNat 64 lo) .full ((stack.drop lo).take n) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (lo + n)) .full (stack.drop (lo + n))) ∗ R) ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 lo) .full ((stack.drop lo).take n) ∗
        ((ptsTo (ab 0) .full (stack.take lo) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (lo + n)) .full (stack.drop (lo + n))) ∗ R)) ?_
    refine AtomSep.sepConj_mono_left _ (AtomSep.Entails.trans ?_ (hPre _ hDstBnd))
    simpa [hSlLen] using ptsTo_bupd_uninit (ab 0 + BitVec.ofNat 64 lo) ((stack.drop lo).take n) (by omega)
  · intro rets; rw [hArgs]
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ (hPost _ rets)) ?_
    refine AtomSep.Entails.trans (by sep_perm :
      (((ptsTo (ab 0) .full (stack.take lo) ∗ ptsTo (ab 0 + BitVec.ofNat 64 (lo + n)) .full (stack.drop (lo + n))) ∗ R) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 lo) .full (List.replicate n 0#8) ∗ ⌜rets.length = 1⌝)) ⊢
      ⌜rets.length = 1⌝ ∗ ((ptsTo (ab 0) .full (stack.take lo) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 lo) .full (List.replicate n 0#8) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (lo + n)) .full (stack.drop (lo + n))) ∗ R)) ?_
    refine AtomSep.pure_sepConj_elim_left fun hRLen => ?_
    match rets, hRLen with
    | [ret0], _ =>
        rw [MlKemV5SymEngine.ptsTo_merge_slice (by omega) (by omega) (by simp)]
        exact hCont ret0

private theorem wpOps_call_memcpy_full
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {R : SepProp}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {stack : List (BitVec 8)} {dstOff srcOff n : Nat}
    (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hMemcpy : KyberKgSampleMemcpyOk envCtx)
    (hLen : stack.length = 25440) (hn : n ≤ 2048)
    (hDstFit : dstOff + n ≤ 25440) (hSrcFit : srcOff + n ≤ 25440)
    (hDisj : dstOff + n ≤ srcOff ∨ srcOff + n ≤ dstOff)
    (hArgs : envGetList env argVars =
      [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
       .int .w64 (ab 0 + BitVec.ofNat 64 srcOff),
       .int .w64 (BitVec.ofNat 64 n)])
    (hCont : ∀ retVal : Val,
      (ptsTo (ab 0) .full (updateBytes stack dstOff ((stack.drop srcOff).take n)) ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (retVal :: env) k) :
    (ptsTo (ab 0) .full stack ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (.call 1 1 argVars :: rest) env k := by
  let srcBs := (stack.drop srcOff).take n
  have hSrcLen : srcBs.length = n := by simp [srcBs, hLen]; omega
  have hDstLen : ((stack.drop dstOff).take n).length = n := by simp [hLen]; omega
  rcases hMemcpy n srcBs hn hSrcLen with ⟨spec, hCall, hPre, hPost⟩
  rcases MlKemV5SymEngine.ptsTo_split_two_disjoint (base := ab 0) (dq := .full) (bs := stack)
    (o1 := dstOff) (l1 := n) (o2 := srcOff) (l2 := n) (by omega) (by omega) hDisj (by omega) with ⟨restP, hSplit, hMerge⟩
  refine MlKemV5SymEngine.wpOps_cons_call_arm64 spec hCall (F := restP ∗ R) ?_ ?_
  · rw [hSplit, hArgs]
    refine AtomSep.Entails.trans (by sep_perm :
      ((ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full ((stack.drop dstOff).take n) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗ restP) ∗ R) ⊢
      (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full ((stack.drop dstOff).take n) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs) ∗ (restP ∗ R)) ?_
    refine AtomSep.sepConj_mono_left _ (AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ ?_)
      (hPre _ _ (MlKemV5SymEngine.bv64_add_toNat_le hBase hDstFit) (MlKemV5SymEngine.bv64_add_toNat_le hBase hSrcFit)))
    simpa [hDstLen] using ptsTo_bupd_uninit (ab 0 + BitVec.ofNat 64 dstOff) ((stack.drop dstOff).take n) (by omega)
  · intro rets; rw [hArgs]
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ (hPost _ _ rets)) ?_
    refine AtomSep.Entails.trans (by sep_perm :
      ((restP ∗ R) ∗ (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗ ⌜rets.length = 1⌝)) ⊢
      ⌜rets.length = 1⌝ ∗ ((ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗ restP) ∗ R)) ?_
    refine AtomSep.pure_sepConj_elim_left fun hRLen => ?_
    match rets, hRLen with
    | [ret0], _ =>
        rw [hMerge srcBs hSrcLen]
        exact hCont ret0

/-! ## 3. Phase 1A (`b0..b2 → b4`): Prologue, Uninit Materialization, `G(seed[0..32))`, & Rodata Spills -/

open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine (
  StackSeg interpStackSegs segsContig stackMatchesSegs partitionSegs stepUninitOpsFast
)

private def rhoWord64 (rho : List (BitVec 8)) (k : Nat) : BitVec 64 :=
  word64OfBytesLE rho (8 * k)

private def kgCst3Vec : BitVec 128 := word128OfBytesLE cst16_off2910Atom.bytes 0
private def kgCst5Vec : BitVec 128 := word128OfBytesLE cst16_off2920Atom.bytes 0
private def kgCst6Vec : BitVec 128 := word128OfBytesLE cst16_off2930Atom.bytes 0
private def kgCst7Vec : BitVec 128 := word128OfBytesLE cst16_off2950Atom.bytes 0
private def kgCst8Vec : BitVec 128 := word128OfBytesLE cst16_off2940Atom.bytes 0

private theorem encodeLE_w128_eq_leBytes128 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := by simp [Val.encodeLE, Arm64.leBytes128]

private theorem encodeLE_w64_eq_leBytes64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by simp [Val.encodeLE, Arm64.leBytes64]

private theorem encodeLE_w128_word128OfBytesLE {bs : List (BitVec 8)} {off : Nat}
    (hFit : off + 16 ≤ bs.length) :
    Val.encodeLE .w128 (.v128 (word128OfBytesLE bs off)) = (bs.drop off).take 16 := by
  rw [encodeLE_w128_eq_leBytes128]; exact AtomSep.Pure.leBytes128_word128OfBytesLE hFit

private structure KgPrologueStack (ab0 seedPtr outPtr : BitVec 64)
    (rho sigma : List (BitVec 8)) (stack : List (BitVec 8)) : Prop where
  len_eq : stack.length = 25440
  rho_hi : stack.take 16 = rho.drop 16
  rho_lo : (stack.drop 16).take 16 = rho.take 16
  hdr_rhoPtr : (stack.drop 32).take 8 = leBytes64 (ab0 + 20944#64)
  hdr_seedPtr : (stack.drop 40).take 8 = leBytes64 seedPtr
  hdr_outPtr : (stack.drop 48).take 8 = leBytes64 outPtr
  hdr_tHatPtr : (stack.drop 56).take 8 = leBytes64 (ab0 + 18896#64)
  cst_64 : (stack.drop 64).take 16 = Val.encodeLE .w128 (.v128 kgCst7Vec)
  cst_80 : (stack.drop 80).take 16 = Val.encodeLE .w128 (.v128 kgCst8Vec)
  cst_96 : (stack.drop 96).take 16 = Val.encodeLE .w128 (.v128 kgCst6Vec)
  cst_112 : (stack.drop 112).take 16 = Val.encodeLE .w128 (.v128 kgCst5Vec)
  ptr_136 : (stack.drop 136).take 8 = leBytes64 (ab0 + 23515#64)
  ptr_144 : (stack.drop 144).take 8 = leBytes64 (ab0 + 21083#64)
  ptr_152 : (stack.drop 152).take 8 = leBytes64 (ab0 + 21336#64)
  cst_192 : (stack.drop 192).take 16 = Val.encodeLE .w128 (.v128 kgCst3Vec)
  rhoDup_208 : (stack.drop 208).take 16 = Val.encodeLE .w128 (.v128 (rhoWord64 rho 3 ++ rhoWord64 rho 3))
  rhoDup_224 : (stack.drop 224).take 16 = Val.encodeLE .w128 (.v128 (rhoWord64 rho 2 ++ rhoWord64 rho 2))
  rhoDup_240 : (stack.drop 240).take 16 = Val.encodeLE .w128 (.v128 (rhoWord64 rho 1 ++ rhoWord64 rho 1))
  rhoDup_256 : (stack.drop 256).take 16 = Val.encodeLE .w128 (.v128 (rhoWord64 rho 0 ++ rhoWord64 rho 0))
  zero_20944 : (stack.drop 20944).take 32 = List.replicate 32 0#8
  sigma_20976 : (stack.drop 20976).take 32 = sigma

private def b4EntryArgs (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 c), .int .w64 (ab0 + 2384#64), .int .w64 (envCtx.symAddr 4),
    .int .w64 (ab0 + 21072#64), .int .w64 (ab0 + 25040#64), .int .w64 (ab0 + 23504#64),
    .int .w64 (ab0 + 23768#64), .int .w64 (ab0 + 25504#64), .int .w64 544#64,
    .int .w64 (ab0 + 23515#64), .int .w64 256#64 ]

private def kgDup64_0 (v : BitVec 128) : BitVec 128 :=
  match evalMlKemRaw 5248 [.v128 v] with | some [.v128 r] => r | _ => 0#128

private def kgDup64_1 (v : BitVec 128) : BitVec 128 :=
  match evalMlKemRaw 5504 [.v128 v] with | some [.v128 r] => r | _ => 0#128

private theorem kgDup64_0_eq (v : BitVec 128) :
    kgDup64_0 v = v.extractLsb' 0 64 ++ v.extractLsb' 0 64 := by
  simp only [kgDup64_0, evalMlKemRaw, MlKemV5BufSim.evalMlKemRawExt,
    Ntt768SimdBase.dup2x64, HookDischarge.CryptoMlKem.Poly.Lane16.lane64,
    HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64]; bv_solve

private theorem kgDup64_1_eq (v : BitVec 128) :
    kgDup64_1 v = v.extractLsb' 64 64 ++ v.extractLsb' 64 64 := by
  simp only [kgDup64_1, evalMlKemRaw, MlKemV5BufSim.evalMlKemRawExt,
    Ntt768SimdBase.dup2x64, HookDischarge.CryptoMlKem.Poly.Lane16.lane64,
    HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64]; bv_solve

/-! ### 3A. `StackSeg` Continuity, Init/Bytes Collectors, & Phase-1A Call Steppers -/

private def segsRangeB (lo : Nat) : List StackSeg → Nat → Bool
  | [], hi => Nat.beq lo hi
  | .uninit sOff sLen :: rest, hi => Nat.beq sOff lo && segsRangeB (lo + sLen) rest hi
  | .zero sOff sLen :: rest, hi => Nat.beq sOff lo && segsRangeB (lo + sLen) rest hi
  | .init sOff sLen _ :: rest, hi => Nat.beq sOff lo && segsRangeB (lo + sLen) rest hi

private theorem segsContig_of_wf_rangeB : ∀ {lo hi : Nat} {segs : List StackSeg},
    (∀ s ∈ segs, s.wf) → segsRangeB lo segs hi = true → segsContig lo segs hi
  | _, _, [], _, h => by simpa [segsRangeB, segsContig] using h
  | _, _, .uninit _ _ :: _, hWf, h => by
      have hW0 : _ ≤ 2 ^ 64 := hWf _ (List.mem_cons_self ..)
      simp only [segsRangeB, Bool.and_eq_true, Nat.beq_eq] at h
      exact ⟨h.1, hW0, segsContig_of_wf_rangeB (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) h.2⟩
  | _, _, .zero _ _ :: _, hWf, h => by
      have hW0 : _ ≤ 2 ^ 64 := hWf _ (List.mem_cons_self ..)
      simp only [segsRangeB, Bool.and_eq_true, Nat.beq_eq] at h
      exact ⟨h.1, hW0, segsContig_of_wf_rangeB (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) h.2⟩
  | _, _, .init _ _ _ :: _, hWf, h => by
      have hW0 := hWf _ (List.mem_cons_self ..)
      simp only [segsRangeB, Bool.and_eq_true, Nat.beq_eq] at h
      exact ⟨h.1, hW0.1, hW0.2, segsContig_of_wf_rangeB (fun s hs => hWf s (List.mem_cons_of_mem _ hs)) h.2⟩

private theorem segsContig_append : ∀ {lo mid hi : Nat} {l r : List StackSeg},
    segsContig lo l mid → segsContig mid r hi → segsContig lo (l ++ r) hi
  | _, _, _, [], _, hl, hr => by rw [hl]; exact hr
  | _, _, _, .uninit _ _ :: _, _, ⟨h1, h2, h3⟩, hr => ⟨h1, h2, segsContig_append h3 hr⟩
  | _, _, _, .zero _ _ :: _, _, ⟨h1, h2, h3⟩, hr => ⟨h1, h2, segsContig_append h3 hr⟩
  | _, _, _, .init _ _ _ :: _, _, ⟨h1, h2, h3, h4⟩, hr => ⟨h1, h2, h3, segsContig_append h4 hr⟩

private theorem spanSegs_wf (hi : Nat) : ∀ {segs : List StackSeg},
    (∀ s ∈ segs, s.wf) →
    (∀ s ∈ (MlKemV5SymEngine.spanSegs hi segs).1, s.wf) ∧
    (∀ s ∈ (MlKemV5SymEngine.spanSegs hi segs).2, s.wf)
  | [], _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | s :: rest, hWf => by
      have h0 := hWf s (List.mem_cons_self ..)
      have ⟨h1, h2⟩ := spanSegs_wf hi (fun x hx => hWf x (List.mem_cons_of_mem _ hx))
      simp only [MlKemV5SymEngine.spanSegs]; split
      · cases hSp : MlKemV5SymEngine.spanSegs hi rest
        rw [hSp] at h1 h2
        exact ⟨(fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ h0) (h1 x)), h2⟩
      · exact ⟨(fun _ h => nomatch h), hWf⟩

private theorem partitionSegs_wf (lo hi : Nat) {segs : List StackSeg} (hWf : ∀ s ∈ segs, s.wf) :
    let p := partitionSegs lo hi segs
    (∀ s ∈ p.1, s.wf) ∧ (∀ s ∈ p.2.1, s.wf) ∧ (∀ s ∈ p.2.2, s.wf) := by
  have hS := MlKemV5SymEngine.splitSegAt_wf hi (MlKemV5SymEngine.splitSegAt_wf lo hWf)
  have ⟨h1, h2⟩ := spanSegs_wf lo hS
  have ⟨h21, h22⟩ := spanSegs_wf hi h2
  exact ⟨h1, h21, h22⟩

private theorem stepSegStore_wf (bases : Nat → BitVec 64) : ∀ {segs segs' : List StackSeg} {off : Nat} {w : MemW} {ev : ExtVal},
    (∀ s ∈ segs, s.wf) → MlKemV5SymEngine.stepSegStore bases segs off w ev = some segs' → ∀ s ∈ segs', s.wf
  | [], _, _, _, _, _, h => nomatch h
  | .uninit sOff sLen :: rest, _, off, w, ev, hWf, h => by
      have h0 : sLen ≤ 2 ^ 64 := hWf _ (List.mem_cons_self ..)
      have hR := fun x hx => hWf x (List.mem_cons_of_mem _ hx)
      simp only [MlKemV5SymEngine.stepSegStore] at h; split at h
      · rename_i hC; simp only [Bool.and_eq_true, Nat.ble_eq] at hC; cases h
        intro s hs; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
        have hW : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
        rcases hs with ((hPre | rfl) | hPost) | hTl
        · split at hPre
          · cases hPre
          · simp only [List.mem_singleton] at hPre; subst hPre; dsimp [StackSeg.wf]; omega
        · exact ⟨Val.encodeLE_length w _, hW⟩
        · split at hPost
          · cases hPost
          · simp only [List.mem_singleton] at hPost; subst hPost; dsimp [StackSeg.wf]; omega
        · exact hR s hTl
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨tl, hTl, rfl⟩
        intro s hs; exact (List.mem_cons.mp hs).elim (fun hEq => hEq ▸ h0) (stepSegStore_wf bases hR hTl s)
  | .zero sOff sLen :: rest, _, off, w, ev, hWf, h => by
      have h0 : sLen ≤ 2 ^ 64 := hWf _ (List.mem_cons_self ..)
      have hR := fun x hx => hWf x (List.mem_cons_of_mem _ hx)
      simp only [MlKemV5SymEngine.stepSegStore] at h; split at h
      · rename_i hC; simp only [Bool.and_eq_true, Nat.ble_eq] at hC; cases h
        intro s hs; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
        have hW : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
        rcases hs with ((hPre | rfl) | hPost) | hTl
        · split at hPre
          · cases hPre
          · simp only [List.mem_singleton] at hPre; subst hPre; dsimp [StackSeg.wf]; omega
        · exact ⟨Val.encodeLE_length w _, hW⟩
        · split at hPost
          · cases hPost
          · simp only [List.mem_singleton] at hPost; subst hPost; dsimp [StackSeg.wf]; omega
        · exact hR s hTl
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨tl, hTl, rfl⟩
        intro s hs; exact (List.mem_cons.mp hs).elim (fun hEq => hEq ▸ h0) (stepSegStore_wf bases hR hTl s)
  | .init sOff sLen bs :: rest, _, off, w, ev, hWf, h => by
      have h0 : bs.length = sLen ∧ sLen ≤ 2 ^ 64 := hWf _ (List.mem_cons_self ..)
      have hR := fun x hx => hWf x (List.mem_cons_of_mem _ hx)
      simp only [MlKemV5SymEngine.stepSegStore] at h; split at h
      · rename_i hC; simp only [Bool.and_eq_true, Nat.ble_eq] at hC; cases h
        intro s hs; rcases List.mem_cons.mp hs with rfl | hTl
        · exact ⟨by rw [MlKemV5SymEngine.updateBytes_length (by rw [Val.encodeLE_length]; omega), h0.1], h0.2⟩
        · exact hR s hTl
      · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨tl, hTl, rfl⟩
        intro s hs; exact (List.mem_cons.mp hs).elim (fun hEq => hEq ▸ h0) (stepSegStore_wf bases hR hTl s)

private theorem extEnvAllExact_eq_all : ∀ l : List ExtVal, extEnvAllExact l = l.all MlKemV5SymEngine.extValIsExact
  | [] => rfl
  | a :: t => by simp [extEnvAllExact, extEnvAllExact_eq_all t]

private theorem stepKgUninitOps_exact_wf {ecfg : ExtCfg} {bases : Nat → BitVec 64}
    {ops : List Op} {senv senv' : List ExtVal} {segs segs' : List StackSeg}
    (hEx : extEnvAllExact senv = true) (hWf : ∀ s ∈ segs, s.wf)
    (hStep : stepKgUninitOps ecfg bases kgSymMap kgAllocaMap ops senv segs = some (senv', segs')) :
    extEnvAllExact senv' = true ∧ ∀ s ∈ segs', s.wf := by
  rw [stepKgUninitOps_eq, MlKemV5SymEngine.stepUninitOpsFast_eq] at hStep
  induction ops generalizing senv segs with
  | nil => cases hStep; exact ⟨hEx, hWf⟩
  | cons op rest ih =>
      simp only [MlKemV5SymEngine.stepUninitOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨e1, s1⟩, hOp, hRest⟩
      have ⟨hEx1, hWf1⟩ : extEnvAllExact e1 = true ∧ ∀ s ∈ s1, s.wf := by
        cases op with
        | pure p argVars =>
            simp only [MlKemV5SymEngine.stepUninitOp] at hOp
            cases hP : MlKemV5SymEngine.stepExtPure { ecfg with allowAny := false } kgSymMap kgAllocaMap p _ with
            | none => rw [hP] at hOp; cases hOp
            | some ev =>
                rw [hP] at hOp; dsimp only at hOp; split at hOp
                · rename_i hEv; cases hOp; exact ⟨by simp [extEnvAllExact, hEv, hEx], hWf⟩
                · cases hOp
        | isaRaw id argVars =>
            simp only [MlKemV5SymEngine.stepUninitOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hOp
            rcases hOp with ⟨_, _, outs, _, hEq⟩; cases hEq
            refine ⟨?_, hWf⟩
            rw [extEnvAllExact_eq_all, List.all_append, Bool.and_eq_true]
            exact ⟨by simp [MlKemV5SymEngine.extValIsExact], by rwa [← extEnvAllExact_eq_all]⟩
        | load w addrVar =>
            simp only [MlKemV5SymEngine.stepUninitOp] at hOp
            cases hEv : extEnvGet senv addrVar <;> rw [hEv] at hOp <;> try cases hOp
            rename_i bi bo; cases bi <;> try cases hOp
            simp only [Option.map_eq_some_iff] at hOp; rcases hOp with ⟨ev, hLd, hEq⟩; cases hEq
            have hLdEx : MlKemV5SymEngine.extValIsExact ev = true := by
              clear ih hRest hEx hWf
              induction segs with
              | nil => cases hLd
              | cons s tl ihS =>
                  cases s with
                  | uninit _ _ => exact ihS hLd
                  | zero _ _ => simp only [MlKemV5SymEngine.stepSegLoad] at hLd; split at hLd; (cases hLd; rfl); exact ihS hLd
                  | init _ _ _ => simp only [MlKemV5SymEngine.stepSegLoad] at hLd; split at hLd; (cases hLd; rfl); exact ihS hLd
            exact ⟨by simp [extEnvAllExact, hLdEx, hEx], hWf⟩
        | store w addrVar valVar =>
            simp only [MlKemV5SymEngine.stepUninitOp] at hOp
            cases hEv : extEnvGet senv addrVar <;> rw [hEv] at hOp <;> try cases hOp
            rename_i bi bo; cases bi <;> try cases hOp
            by_cases hExV : MlKemV5SymEngine.extValIsExact (extEnvGet senv valVar) = true
            · simp only [hExV, ite_true, Option.map_eq_some_iff] at hOp
              rcases hOp with ⟨s1', hSt, hEq⟩; cases hEq; exact ⟨hEx, stepSegStore_wf bases hWf hSt⟩
            · simp [hExV] at hOp
        | _ => cases hOp
      exact ih hEx1 hWf1 hRest

private def segsAllInit : List StackSeg → Bool
  | [] => true
  | .uninit _ _ :: _ => false
  | .zero _ _ :: rest => segsAllInit rest
  | .init _ _ _ :: rest => segsAllInit rest

private theorem segsAllInit_sound (base : BitVec 64) :
    ∀ {lo hi : Nat} {segs : List StackSeg},
      segsContig lo segs hi → hi - lo ≤ 2 ^ 64 → segsAllInit segs = true →
      ∃ bs : List (BitVec 8), bs.length = hi - lo ∧ interpStackSegs base segs = ptsTo (base + BitVec.ofNat 64 lo) .full bs
  | _, _, [], hC, _, _ => ⟨[], by subst hC; simp, by subst hC; simp [interpStackSegs, AtomSep.ptsTo_nil]⟩
  | _, _, .uninit _ _ :: _, _, _, hI => by cases hI
  | _, hi, .zero sOff sLen :: rest, hC, hBnd, hI => by
      rcases hC with ⟨rfl, _, hR⟩
      have hLe := MlKemV5SymEngine.segsContig_end_le hR
      have ⟨tl, hTlLen, hTlInt⟩ := segsAllInit_sound base hR (by omega) hI
      refine ⟨List.replicate sLen 0#8 ++ tl, by simp [hTlLen]; omega, ?_⟩
      simp only [interpStackSegs, StackSeg.interp, hTlInt]
      have hApp : ptsTo (base + BitVec.ofNat 64 sOff) .full (List.replicate sLen 0#8 ++ tl) =
          ptsTo (base + BitVec.ofNat 64 sOff) .full (List.replicate sLen 0#8) ∗
          ptsTo ((base + BitVec.ofNat 64 sOff) + BitVec.ofNat 64 (List.replicate sLen 0#8).length) .full tl :=
        AtomSep.ptsTo_append (by simp [hTlLen]; omega)
      simpa [List.length_replicate, MlKemV5SymEngine.bv64_add_ofNat_add] using hApp.symm
  | _, hi, .init sOff sLen b0 :: rest, hC, hBnd, hI => by
      rcases hC with ⟨rfl, hB0, _, hR⟩
      have hLe := MlKemV5SymEngine.segsContig_end_le hR
      have ⟨tl, hTlLen, hTlInt⟩ := segsAllInit_sound base hR (by omega) hI
      refine ⟨b0 ++ tl, by simp [hB0, hTlLen]; omega, ?_⟩
      simp only [interpStackSegs, StackSeg.interp, hTlInt]
      have hApp : ptsTo (base + BitVec.ofNat 64 sOff) .full (b0 ++ tl) =
          ptsTo (base + BitVec.ofNat 64 sOff) .full b0 ∗
          ptsTo ((base + BitVec.ofNat 64 sOff) + BitVec.ofNat 64 b0.length) .full tl :=
        AtomSep.ptsTo_append (by simp [hB0, hTlLen]; omega)
      simpa [hB0, MlKemV5SymEngine.bv64_add_ofNat_add] using hApp.symm

private def collectInitBytes : List StackSeg → Option (List (BitVec 8))
  | [] => some []
  | .uninit _ _ :: _ => none
  | .zero _ n :: rest => (collectInitBytes rest).map (List.replicate n 0#8 ++ ·)
  | .init _ _ bs :: rest => (collectInitBytes rest).map (bs ++ ·)

private theorem collectInitBytes_sound (base : BitVec 64) :
    ∀ {lo hi : Nat} {segs : List StackSeg} {bs : List (BitVec 8)},
      segsContig lo segs hi → hi - lo ≤ 2 ^ 64 → collectInitBytes segs = some bs →
      bs.length = hi - lo ∧ interpStackSegs base segs = ptsTo (base + BitVec.ofNat 64 lo) .full bs
  | _, _, [], _, hC, _, hCol => by subst hC; cases hCol; simp [interpStackSegs, AtomSep.ptsTo_nil]
  | _, _, .uninit _ _ :: _, _, _, _, hCol => by cases hCol
  | _, _, .zero sOff sLen :: rest, _, hC, hBnd, hCol => by
      rcases hC with ⟨rfl, _, hR⟩
      simp only [collectInitBytes, Option.map_eq_some_iff] at hCol; rcases hCol with ⟨tl, hTl, rfl⟩
      have hLe := MlKemV5SymEngine.segsContig_end_le hR
      have ⟨hTlLen, hTlInt⟩ := collectInitBytes_sound base hR (by omega) hTl
      refine ⟨by simp [hTlLen]; omega, ?_⟩
      simp only [interpStackSegs, StackSeg.interp, hTlInt]
      have hApp : ptsTo (base + BitVec.ofNat 64 sOff) .full (List.replicate sLen 0#8 ++ tl) =
          ptsTo (base + BitVec.ofNat 64 sOff) .full (List.replicate sLen 0#8) ∗
          ptsTo ((base + BitVec.ofNat 64 sOff) + BitVec.ofNat 64 (List.replicate sLen 0#8).length) .full tl :=
        AtomSep.ptsTo_append (by simp [hTlLen]; omega)
      simpa [List.length_replicate, MlKemV5SymEngine.bv64_add_ofNat_add] using hApp.symm
  | _, _, .init sOff sLen b0 :: rest, _, hC, hBnd, hCol => by
      rcases hC with ⟨rfl, hB0, _, hR⟩
      simp only [collectInitBytes, Option.map_eq_some_iff] at hCol; rcases hCol with ⟨tl, hTl, rfl⟩
      have hLe := MlKemV5SymEngine.segsContig_end_le hR
      have ⟨hTlLen, hTlInt⟩ := collectInitBytes_sound base hR (by omega) hTl
      refine ⟨by simp [hB0, hTlLen]; omega, ?_⟩
      simp only [interpStackSegs, StackSeg.interp, hTlInt]
      have hApp : ptsTo (base + BitVec.ofNat 64 sOff) .full (b0 ++ tl) =
          ptsTo (base + BitVec.ofNat 64 sOff) .full b0 ∗
          ptsTo ((base + BitVec.ofNat 64 sOff) + BitVec.ofNat 64 b0.length) .full tl :=
        AtomSep.ptsTo_append (by simp [hB0, hTlLen]; omega)
      simpa [hB0, MlKemV5SymEngine.bv64_add_ofNat_add] using hApp.symm

private def findInitSeg (off len : Nat) : List StackSeg → Option (List (BitVec 8))
  | [] => none
  | .init sOff sLen bs :: rest => if Nat.beq sOff off && Nat.beq sLen len then some bs else findInitSeg off len rest
  | _ :: rest => findInitSeg off len rest

private theorem findInitSeg_sound {stack : List (BitVec 8)} {off len : Nat} {bs : List (BitVec 8)}
    {segs : List StackSeg} (hM : stackMatchesSegs 0 stack segs) (h : findInitSeg off len segs = some bs) :
    (stack.drop off).take len = bs := by
  induction segs with
  | nil => cases h
  | cons s rest ih =>
      cases s with
      | uninit _ _ => exact ih hM h
      | zero _ _ => exact ih hM.2 h
      | init sOff sLen b0 =>
          simp only [findInitSeg] at h; split at h
          · rename_i hC; simp only [Bool.and_eq_true, Nat.beq_eq] at hC; rcases hC with ⟨rfl, rfl⟩; cases h; simpa using hM.1
          · exact ih hM.2 h

private theorem wpOps_call_memset_segs
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hMemset : KyberKgSampleMemsetOk envCtx) {lo n : Nat} (hn : n ≤ 10240) (hFit : lo + n ≤ 25440)
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {segs : List StackSeg} {R : SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (ab 0 + BitVec.ofNat 64 lo), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 n)])
    (hWf : ∀ s ∈ segs, s.wf) (hMidC : segsContig lo (partitionSegs lo (lo + n) segs).2.1 (lo + n))
    (hCont : ∀ ret0 : Val,
      let p := partitionSegs lo (lo + n) segs
      (interpStackSegs (ab 0) (p.1 ++ [.zero lo n] ++ p.2.2) ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (ret0 :: env) k) :
    (interpStackSegs (ab 0) segs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k := by
  rcases hMemset n hn with ⟨spec, hCall, hPre, hPost⟩
  have hPart := MlKemV5SymEngine.partitionSegs_interp (ab 0) lo (lo + n) hWf
  set p := partitionSegs lo (lo + n) segs
  have hDown : interpStackSegs (ab 0) p.2.1 ⊢ |==> ptsToUninit (ab 0 + BitVec.ofNat 64 lo) n := by
    simpa [Nat.add_sub_cancel_left] using MlKemV5SymEngine.interpStackSegs_to_uninit (ab 0) hMidC (by omega)
  refine MlKemV5SymEngine.wpOps_cons_call_arm64 spec hCall
    (F := (interpStackSegs (ab 0) p.1 ∗ interpStackSegs (ab 0) p.2.2) ∗ R) ?_ ?_
  · rw [hPart, hArgs]
    refine AtomSep.Entails.trans (by sep_perm :
      ((interpStackSegs (ab 0) p.1 ∗ interpStackSegs (ab 0) p.2.1 ∗ interpStackSegs (ab 0) p.2.2) ∗ R) ⊢
      interpStackSegs (ab 0) p.2.1 ∗ ((interpStackSegs (ab 0) p.1 ∗ interpStackSegs (ab 0) p.2.2) ∗ R)) ?_
    exact AtomSep.sepConj_mono_left _ (AtomSep.Entails.trans hDown (hPre _ (MlKemV5SymEngine.bv64_add_toNat_le hBase hFit)))
  · intro rets; rw [hArgs]
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ (hPost _ rets)) ?_
    refine AtomSep.Entails.trans (by sep_perm :
      (((interpStackSegs (ab 0) p.1 ∗ interpStackSegs (ab 0) p.2.2) ∗ R) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 lo) .full (List.replicate n 0#8) ∗ ⌜rets.length = 1⌝)) ⊢
      ⌜rets.length = 1⌝ ∗ ((interpStackSegs (ab 0) p.1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 lo) .full (List.replicate n 0#8) ∗ interpStackSegs (ab 0) p.2.2) ∗ R)) ?_
    refine AtomSep.pure_sepConj_elim_left fun hRLen => ?_
    match rets, hRLen with
    | [ret0], _ =>
        refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left R ?_) (hCont ret0)
        simp only [MlKemV5SymEngine.interpStackSegs_append, interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp]; sep_perm

private theorem wpOps_call_memcpy_init_left
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hMemcpy : KyberKgSampleMemcpyOk envCtx)
    {dstLo srcLo n : Nat} (hn : n ≤ 2048) (hOrd : dstLo + n ≤ srcLo) (hFit : srcLo + n ≤ 25440)
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {segs : List StackSeg} {R : SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (ab 0 + BitVec.ofNat 64 dstLo), .int .w64 (ab 0 + BitVec.ofNat 64 srcLo),
       .int .w64 (BitVec.ofNat 64 n)])
    (hWf : ∀ s ∈ segs, s.wf)
    (hSrcC : segsContig srcLo (partitionSegs srcLo (srcLo + n) segs).2.1 (srcLo + n))
    (hSrcI : segsAllInit (partitionSegs srcLo (srcLo + n) segs).2.1 = true)
    (hBefWf : ∀ s ∈ (partitionSegs srcLo (srcLo + n) segs).1, s.wf)
    (hDstC : segsContig dstLo (partitionSegs dstLo (dstLo + n) (partitionSegs srcLo (srcLo + n) segs).1).2.1 (dstLo + n))
    (hCont : ∀ (ret0 : Val) (cpBs : List (BitVec 8)), cpBs.length = n →
      let pS := partitionSegs srcLo (srcLo + n) segs
      let pD := partitionSegs dstLo (dstLo + n) pS.1
      (interpStackSegs (ab 0) ((pD.1 ++ [.init dstLo n cpBs] ++ pD.2.2) ++ [.init srcLo n cpBs] ++ pS.2.2) ∗ R) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (ret0 :: env) k) :
    (interpStackSegs (ab 0) segs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (.call 1 1 argVars :: rest) env k := by
  have hPartS := MlKemV5SymEngine.partitionSegs_interp (ab 0) srcLo (srcLo + n) hWf
  set pS := partitionSegs srcLo (srcLo + n) segs
  have ⟨cpBs, hCpLen, hSrcInt⟩ := segsAllInit_sound (ab 0) hSrcC (by omega) hSrcI
  rw [Nat.add_sub_cancel_left] at hCpLen
  have hPartD := MlKemV5SymEngine.partitionSegs_interp (ab 0) dstLo (dstLo + n) hBefWf
  set pD := partitionSegs dstLo (dstLo + n) pS.1
  rcases hMemcpy n cpBs hn hCpLen with ⟨spec, hCall, hPre, hPost⟩
  have hDown : interpStackSegs (ab 0) pD.2.1 ⊢ |==> ptsToUninit (ab 0 + BitVec.ofNat 64 dstLo) n := by
    simpa [Nat.add_sub_cancel_left] using MlKemV5SymEngine.interpStackSegs_to_uninit (ab 0) hDstC (by omega)
  refine MlKemV5SymEngine.wpOps_cons_call_arm64 spec hCall
    (F := ((interpStackSegs (ab 0) pD.1 ∗ interpStackSegs (ab 0) pD.2.2) ∗ interpStackSegs (ab 0) pS.2.2) ∗ R) ?_ ?_
  · rw [hPartS, hPartD, hSrcInt, hArgs]
    refine AtomSep.Entails.trans (by sep_perm :
      ((((interpStackSegs (ab 0) pD.1 ∗ interpStackSegs (ab 0) pD.2.1 ∗ interpStackSegs (ab 0) pD.2.2) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full cpBs ∗ interpStackSegs (ab 0) pS.2.2)) ∗ R) ⊢
      (interpStackSegs (ab 0) pD.2.1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full cpBs) ∗
        (((interpStackSegs (ab 0) pD.1 ∗ interpStackSegs (ab 0) pD.2.2) ∗ interpStackSegs (ab 0) pS.2.2) ∗ R)) ?_
    exact AtomSep.sepConj_mono_left _ (AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ hDown)
      (hPre _ _ (MlKemV5SymEngine.bv64_add_toNat_le hBase (by omega)) (MlKemV5SymEngine.bv64_add_toNat_le hBase hFit)))
  · intro rets; rw [hArgs]
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ (hPost _ _ rets)) ?_
    refine AtomSep.Entails.trans (by sep_perm :
      ((((interpStackSegs (ab 0) pD.1 ∗ interpStackSegs (ab 0) pD.2.2) ∗ interpStackSegs (ab 0) pS.2.2) ∗ R) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 dstLo) .full cpBs ∗
         ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full cpBs ∗ ⌜rets.length = 1⌝)) ⊢
      ⌜rets.length = 1⌝ ∗ (((interpStackSegs (ab 0) pD.1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 dstLo) .full cpBs ∗ interpStackSegs (ab 0) pD.2.2) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 srcLo) .full cpBs ∗ interpStackSegs (ab 0) pS.2.2) ∗ R)) ?_
    refine AtomSep.pure_sepConj_elim_left fun hRLen => ?_
    match rets, hRLen with
    | [ret0], _ =>
        refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left R ?_) (hCont ret0 cpBs hCpLen)
        simp only [MlKemV5SymEngine.interpStackSegs_append, interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp]; sep_perm

private theorem wpOps_call_keccak72_segs
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {seedPtr : BitVec 64} {dqSeed : Dfrac}
    {seed32 : List (BitVec 8)} (hSeedBnd : seedPtr.toNat + 32 ≤ 2 ^ 64)
    (hSeedLen : seed32.length = 32) (hKeccak72 : KyberKgSampleKeccak72Ok envCtx)
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {segs : List StackSeg} {slBs : List (BitVec 8)} {R : SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (ab 0 + 23504#64), .int .w64 (ab 0 + 21072#64), .int .w64 (ab 0 + 2384#64)])
    (hWf : ∀ s ∈ segs, s.wf)
    (hAC : segsContig 23504 (partitionSegs 23504 23536 segs).2.1 23536)
    (hCol : collectInitBytes (partitionSegs 23504 23536 segs).2.1 = some slBs)
    (hSlEq : slBs = keccakSlicePairBytes seedPtr 32 seedPtr 32)
    (hAWf : ∀ s ∈ (partitionSegs 23504 23536 segs).1, s.wf)
    (hBC : segsContig 21072 (partitionSegs 21072 21136 (partitionSegs 23504 23536 segs).1).2.1 21136)
    (hBWf : ∀ s ∈ (partitionSegs 21072 21136 (partitionSegs 23504 23536 segs).1).1, s.wf)
    (hCO1 : (partitionSegs 2384 2448 (partitionSegs 21072 21136 (partitionSegs 23504 23536 segs).1).1).2.1 = [.uninit 2384 64])
    (hCont : ∀ ret0 : Val,
      let pA := partitionSegs 23504 23536 segs
      let pB := partitionSegs 21072 21136 pA.1
      let pC := partitionSegs 2384 2448 pB.1
      let g := sha3_512List seed32
      let segs' := ((pC.1 ++ [.init 2384 64 g] ++ pC.2.2) ++ [.init 21072 64 g] ++ pB.2.2) ++ [.init 23504 32 slBs] ++ pA.2.2
      (interpStackSegs (ab 0) segs' ∗ (ptsTo seedPtr dqSeed seed32 ∗ R)) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (ret0 :: env) k) :
    (interpStackSegs (ab 0) segs ∗ (ptsTo seedPtr dqSeed seed32 ∗ R)) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) (.call 2 1 argVars :: rest) env k := by
  have hPartA := MlKemV5SymEngine.partitionSegs_interp (ab 0) 23504 23536 hWf
  set pA := partitionSegs 23504 23536 segs
  have ⟨_, hSlInt⟩ := collectInitBytes_sound (ab 0) hAC (by decide) hCol
  have hPartB := MlKemV5SymEngine.partitionSegs_interp (ab 0) 21072 21136 hAWf
  set pB := partitionSegs 21072 21136 pA.1
  have hPartC := MlKemV5SymEngine.partitionSegs_interp (ab 0) 2384 2448 hBWf
  set pC := partitionSegs 2384 2448 pB.1
  rcases hKeccak72 dqSeed seedPtr seed32 hSeedLen hSeedBnd with ⟨spec, hCall, hPre, hPost⟩
  have hDown0 : interpStackSegs (ab 0) pB.2.1 ⊢ |==> ptsToUninit (ab 0 + 21072#64) 64 := by
    simpa using MlKemV5SymEngine.interpStackSegs_to_uninit (ab 0) hBC (by decide)
  have hO1Eq : interpStackSegs (ab 0) pC.2.1 = ptsToUninit (ab 0 + 2384#64) 64 := by
    rw [hCO1]; simp [interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp]
  let Frest := (((interpStackSegs (ab 0) pC.1 ∗ interpStackSegs (ab 0) pC.2.2) ∗
      interpStackSegs (ab 0) pB.2.2) ∗ interpStackSegs (ab 0) pA.2.2) ∗ R
  refine MlKemV5SymEngine.wpOps_cons_call_arm64 spec hCall (F := Frest) ?_ ?_
  · rw [hPartA, hPartB, hPartC, hSlInt, hSlEq, hO1Eq, hArgs]
    refine AtomSep.Entails.trans (show
      (((((interpStackSegs (ab 0) pC.1 ∗ ptsToUninit (ab 0 + 2384#64) 64 ∗ interpStackSegs (ab 0) pC.2.2) ∗
        interpStackSegs (ab 0) pB.2.1 ∗ interpStackSegs (ab 0) pB.2.2) ∗
        ptsTo (ab 0 + 23504#64) .full (keccakSlicePairBytes seedPtr 32 seedPtr 32) ∗ interpStackSegs (ab 0) pA.2.2) ∗
        (ptsTo seedPtr dqSeed seed32 ∗ R)) ⊢
      (ptsTo (ab 0 + 23504#64) .full (keccakSlicePairBytes seedPtr 32 seedPtr 32) ∗
        ptsTo seedPtr dqSeed seed32 ∗ interpStackSegs (ab 0) pB.2.1 ∗ ptsToUninit (ab 0 + 2384#64) 64) ∗ Frest) by
      dsimp only [Frest]; sep_perm) ?_
    refine AtomSep.sepConj_mono_left Frest (AtomSep.Entails.trans ?_ (hPre _ _ _))
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ hDown0))
  · intro rets; rw [hArgs]
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_right Frest (hPost _ _ _ rets)) ?_
    set g := sha3_512List seed32
    refine AtomSep.Entails.trans (show
      (Frest ∗ (ptsTo (ab 0 + 23504#64) .full (keccakSlicePairBytes seedPtr 32 seedPtr 32) ∗
        ptsTo seedPtr dqSeed seed32 ∗ ptsTo (ab 0 + 21072#64) .full g ∗
        ptsTo (ab 0 + 2384#64) .full g ∗ ⌜rets.length = 1⌝)) ⊢
      ⌜rets.length = 1⌝ ∗
        ((((interpStackSegs (ab 0) pC.1 ∗ ptsTo (ab 0 + 2384#64) .full g ∗ interpStackSegs (ab 0) pC.2.2) ∗
          ptsTo (ab 0 + 21072#64) .full g ∗ interpStackSegs (ab 0) pB.2.2) ∗
          ptsTo (ab 0 + 23504#64) .full (keccakSlicePairBytes seedPtr 32 seedPtr 32) ∗ interpStackSegs (ab 0) pA.2.2) ∗
          (ptsTo seedPtr dqSeed seed32 ∗ R)) by
      dsimp only [Frest]; sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun hRLen => ?_
    match rets, hRLen with
    | [ret0], _ =>
        refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ ?_) (hCont ret0)
        rw [← hSlEq]; simp only [MlKemV5SymEngine.interpStackSegs_append, interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp]; sep_perm

/-! ### 3B. Single-Pass Symbolic Phase 1A (`b0..b2 → b4`) Certificate & Proof -/

private def p1aSlBs (seedPtr : BitVec 64) : List (BitVec 8) :=
  Val.encodeLE .w64 (.int .w64 seedPtr) ++
    (Val.encodeLE .w64 (.int .w64 32#64) ++
    (Val.encodeLE .w64 (.int .w64 seedPtr) ++
    (Val.encodeLE .w64 (.int .w64 32#64) ++ [])))

private def p1aOutSlots16 (g0 g1 g2 g3 : BitVec 128) : List (Nat × BitVec 128) :=
  [(0, g1), (16, g0), (64, kgCst7Vec), (80, kgCst8Vec), (96, kgCst6Vec), (112, kgCst5Vec),
   (192, kgCst3Vec), (208, kgDup64_1 g1), (224, kgDup64_0 g1), (240, kgDup64_1 g0),
   (256, kgDup64_0 g0), (20976, g2), (20992, g3)]

private def p1aWrBoxes : List (Nat × Nat) :=
  [(0, 32), (64, 64), (136, 16), (192, 80), (20976, 32)]

private def p1aUninitEval (ab0 seedPtr outPtr : BitVec 64) (envCtx : Arm64EnvCtx)
    (ret1 ret2 ret3 : Val) (cpBs : List (BitVec 8)) :=
  match stepKgUninitOps kgExtCfg (kgBasesFn ab0 envCtx) kgSymMap kgAllocaMap (kgBlk 0).ops
      [.val (.int .w64 seedPtr), .val (.int .w64 outPtr)] [.uninit 0 25440] with
  | none => none
  | some (e0, s0) =>
    match forceExtValList (([43, 39, 37, 45, 50, 27, 53, 32, 47, 30, 71, 58] : List VarId).map (extEnvGet e0)).reverse with
    | a1r =>
      match stepKgUninitOps kgExtCfg (kgBasesFn ab0 envCtx) kgSymMap kgAllocaMap ((kgBlk 1).ops.take 6) a1r s0 with
      | none => none
      | some (e1a, s1a) =>
        match partitionSegs 10704 12240 s1a with
        | (p1L, p1M, p1R) =>
          match stepKgUninitOps kgExtCfg (kgBasesFn ab0 envCtx) kgSymMap kgAllocaMap (((kgBlk 1).ops.drop 7).take 8)
              (.val ret1 :: e1a) (p1L ++ [StackSeg.zero 10704 1536] ++ p1R) with
          | none => none
          | some (e1c, s1c) =>
            match partitionSegs 10704 12752 s1c with
            | (p2SL, p2SM, p2SR) =>
              match partitionSegs 8656 10704 p2SL with
              | (p2DL, p2DM, p2DR) =>
                match stepKgUninitOps kgExtCfg (kgBasesFn ab0 envCtx) kgSymMap kgAllocaMap (((kgBlk 1).ops.drop 16).take 23)
                    (.val ret2 :: e1c) ((p2DL ++ [StackSeg.init 8656 2048 cpBs] ++ p2DR) ++ [StackSeg.init 10704 2048 cpBs] ++ p2SR) with
                | none => none
                | some (e1e, s1e) =>
                  match partitionSegs 10704 20944 s1e with
                  | (p3L, p3M, p3R) =>
                    match stepKgUninitOps kgExtCfg (kgBasesFn ab0 envCtx) kgSymMap kgAllocaMap (((kgBlk 1).ops.drop 40).take 29)
                        (.val ret3 :: e1e) (p3L ++ [StackSeg.zero 10704 10240] ++ p3R) with
                    | none => none
                    | some (e1g, s1g) =>
                      match partitionSegs 23504 23536 s1g with
                      | (pAL, pAM, pAR) =>
                        match partitionSegs 21072 21136 pAL with
                        | (pBL, pBM, pBR) =>
                          match partitionSegs 2384 2448 pBL with
                          | (pCL, pCM, pCR) =>
                            some (extEnvAllExact a1r,
                             ([14, 13, 12] : List VarId).map (extEnvGet e1a), segsRangeB 10704 p1M 12240,
                             ([2, 0, 4] : List VarId).map (extEnvGet e1c), segsRangeB 10704 p2SM 12752, segsAllInit p2SM,
                             segsRangeB 8656 p2DM 10704,
                             ([12, 8, 3] : List VarId).map (extEnvGet e1e), segsRangeB 10704 p3M 20944,
                             ([13, 11, 10] : List VarId).map (extEnvGet e1g), segsRangeB 23504 pAM 23536, collectInitBytes pAM,
                             segsRangeB 21072 pBM 21136, pCM,
                             segsRangeB 0 pCL 2384, segsRangeB 2448 pCR 21072,
                             segsRangeB 21136 pBR 23504, segsRangeB 23536 pAR 25440,
                             findInitSeg 32 8 pCL, findInitSeg 40 8 pCL, findInitSeg 48 8 pCL, findInitSeg 56 8 pCL,
                             findInitSeg 152 8 pCL, findInitSeg 20944 16 pCR, findInitSeg 20960 16 pCR)

private def p1aExtEval (ab0 seedPtr outPtr : BitVec 64) (envCtx : Arm64EnvCtx)
    (ret1 ret2 ret3 ret4 : Val) (cpBs : List (BitVec 8))
    (g0 g1 g2 g3 : BitVec 128) (stack0 : List (BitVec 8)) :=
  match stepKgUninitOps kgExtCfg (kgBasesFn ab0 envCtx) kgSymMap kgAllocaMap (kgBlk 0).ops
      [.val (.int .w64 seedPtr), .val (.int .w64 outPtr)] [.uninit 0 25440] with
  | none => none
  | some (e0, s0) =>
    match forceExtValList (([43, 39, 37, 45, 50, 27, 53, 32, 47, 30, 71, 58] : List VarId).map (extEnvGet e0)).reverse with
    | a1r =>
      match stepKgUninitOps kgExtCfg (kgBasesFn ab0 envCtx) kgSymMap kgAllocaMap ((kgBlk 1).ops.take 6) a1r s0 with
      | none => none
      | some (e1a, s1a) =>
        match partitionSegs 10704 12240 s1a with
        | (p1L, _, p1R) =>
          match stepKgUninitOps kgExtCfg (kgBasesFn ab0 envCtx) kgSymMap kgAllocaMap (((kgBlk 1).ops.drop 7).take 8)
              (.val ret1 :: e1a) (p1L ++ [StackSeg.zero 10704 1536] ++ p1R) with
          | none => none
          | some (e1c, s1c) =>
            match partitionSegs 10704 12752 s1c with
            | (p2SL, _, p2SR) =>
              match partitionSegs 8656 10704 p2SL with
              | (p2DL, _, p2DR) =>
                match stepKgUninitOps kgExtCfg (kgBasesFn ab0 envCtx) kgSymMap kgAllocaMap (((kgBlk 1).ops.drop 16).take 23)
                    (.val ret2 :: e1c) ((p2DL ++ [StackSeg.init 8656 2048 cpBs] ++ p2DR) ++ [StackSeg.init 10704 2048 cpBs] ++ p2SR) with
                | none => none
                | some (e1e, s1e) =>
                  match partitionSegs 10704 20944 s1e with
                  | (p3L, _, p3R) =>
                    match stepKgUninitOps kgExtCfg (kgBasesFn ab0 envCtx) kgSymMap kgAllocaMap (((kgBlk 1).ops.drop 40).take 29)
                        (.val ret3 :: e1e) (p3L ++ [StackSeg.zero 10704 10240] ++ p3R) with
                    | none => none
                    | some (e1g, _) =>
                      match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk 1).ops.drop 71)
                          (.ptr 0 21104 :: .val ret4 :: e1g)
                          (mkKgExtBuf ab0 none [(21072, g0), (21088, g1), (21104, g2), (21120, g3)] [] stack0 :: kgRoExtBufs envCtx) with
                      | none => none
                      | some (eB1, b1s) =>
                        match b1s with
                        | [] => none
                        | eb1 :: ro1 =>
                          match forceExtValList (([21, 25, 43, 20, 100, 99, 98, 97, 96, 0, 9, 7, 31, 5, 1] : List VarId).map (extEnvGet eB1)).reverse with
                          | sargs2r =>
                            match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap (kgBlk 2).ops sargs2r (eb1 :: ro1) with
                            | none => none
                            | some (eB2, b2s) =>
                              match b2s with
                              | [] => none
                              | eb2 :: ro2 =>
                                some (ro1, eb1.base, eb1.len, eb1.dq, eb1.constBytes,
                                 ro2, eb2.base, eb2.len, eb2.dq, eb2.constBytes, clobInBoxes eb2.clobbered p1aWrBoxes,
                                 ([56, 54, 53, 52, 51, 50, 49, 48, 45, 44, 43] : List VarId).map (extEnvGet eB2),
                                 (p1aOutSlots16 g0 g1 g2 g3).map (fun (p : Nat × BitVec 128) => lookupSlot p.1 .w128 eb2.slots),
                                 lookupSlot 136 .w64 eb2.slots, lookupSlot 144 .w64 eb2.slots)

set_option maxRecDepth 2048 in
private theorem p1aUninitOk_holds (ab0 seedPtr outPtr : BitVec 64) (envCtx : Arm64EnvCtx)
    (ret1 ret2 ret3 : Val) (cpBs : List (BitVec 8)) :
    p1aUninitEval ab0 seedPtr outPtr envCtx ret1 ret2 ret3 cpBs =
      some (true,
       [.ptr 0 10704, .val (.int .w64 0#64), .val (.int .w64 1536#64)], true,
       [.ptr 0 8656, .ptr 0 10704, .val (.int .w64 2048#64)], true, true,
       true,
       [.ptr 0 10704, .val (.int .w64 0#64), .val (.int .w64 10240#64)], true,
       [.ptr 0 23504, .ptr 0 21072, .ptr 0 2384], true, some (p1aSlBs seedPtr),
       true, [.uninit 2384 64],
       true, true, true, true,
       some (Val.encodeLE .w64 (.int .w64 (ab0 + 20944#64))),
       some (Val.encodeLE .w64 (.int .w64 seedPtr)),
       some (Val.encodeLE .w64 (.int .w64 outPtr)),
       some (Val.encodeLE .w64 (.int .w64 (ab0 + 18896#64))),
       some (Val.encodeLE .w64 (.int .w64 (ab0 + 21336#64))),
       some (Val.encodeLE .w128 (.v128 0#128)),
       some (Val.encodeLE .w128 (.v128 0#128))) := by rfl_kernel

set_option maxRecDepth 2048 in
private theorem p1aExtOk_holds (ab0 seedPtr outPtr : BitVec 64) (envCtx : Arm64EnvCtx)
    (ret1 ret2 ret3 ret4 : Val) (cpBs : List (BitVec 8))
    (g0 g1 g2 g3 : BitVec 128) (stack0 : List (BitVec 8)) :
    p1aExtEval ab0 seedPtr outPtr envCtx ret1 ret2 ret3 ret4 cpBs g0 g1 g2 g3 stack0 =
      some (kgRoExtBufs envCtx, ab0, 25440, .full, some stack0,
       kgRoExtBufs envCtx, ab0, 25440, .full, some stack0, true,
       [.val (.int .w64 0#64), .ptr 0 2384, .ptr 2 0, .ptr 0 21072, .ptr 0 25040, .ptr 0 23504,
        .ptr 0 23768, .ptr 0 25504, .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64)],
       (p1aOutSlots16 g0 g1 g2 g3).map (fun p => some (.val (.v128 p.2))),
       some (.ptr 0 23515), some (.ptr 0 21083)) := by rfl_kernel

private theorem kyberKgV5_phase1A_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {outPtr seedPtr : BitVec 64} {dqSeed : Dfrac}
    {seed : List.Vector (BitVec 8) 64} {F : SepProp}
    (hMemset : KyberKgSampleMemsetOk envCtx)
    (hMemcpy : KyberKgSampleMemcpyOk envCtx)
    (hKeccak72 : KyberKgSampleKeccak72Ok envCtx)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hSeedBnd : seedPtr.toNat + 32 ≤ 2 ^ 64)
    (hCont : ∀ stack : List (BitVec 8),
      let g := sha3_512List (seed.toList.take 32)
      KgPrologueStack (ab 0) seedPtr outPtr (g.take 32) (g.drop 32) stack →
      (ptsTo (ab 0) .full stack ∗
        ptsTo seedPtr dqSeed (seed.toList.take 32) ∗
        KyberKgSampleRoCtx envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 4 (b4EntryArgs (ab 0) envCtx 0) []) :
    (ptsToUninit (ab 0) 25440 ∗
      ptsTo seedPtr dqSeed (seed.toList.take 32) ∗
      KyberKgSampleRoCtx envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 0 [.int .w64 outPtr, .int .w64 seedPtr] [] := by
  let bases := kgBasesFn (ab 0) envCtx
  set seed32 := seed.toList.take 32
  have hSeedLen : seed32.length = 32 := by simp [seed32]
  set g := sha3_512List seed32
  have hGLen : g.length = 64 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.sha3_512List_length seed32
  set rho := g.take 32; set sigma := g.drop 32
  let g0 := word128OfBytesLE g 0; let g1 := word128OfBytesLE g 16
  let g2 := word128OfBytesLE g 32; let g3 := word128OfBytesLE g 48
  let zVal : Val := .int .w64 0#64
  have hWfInit : ∀ s ∈ ([.uninit 0 25440] : List StackSeg), s.wf := fun s hs => by simp at hs; subst hs; dsimp [StackSeg.wf]; decide
  have h00 := p1aUninitOk_holds (ab 0) seedPtr outPtr envCtx zVal zVal zVal []
  unfold p1aUninitEval at h00
  cases hE0 : stepKgUninitOps kgExtCfg bases kgSymMap kgAllocaMap (kgBlk 0).ops
      [.val (.int .w64 seedPtr), .val (.int .w64 outPtr)] [.uninit 0 25440] with
  | none => rw [hE0] at h00; cases h00
  | some p0 =>
    rcases p0 with ⟨e0, s0⟩; rw [hE0] at h00; dsimp only at h00; rw [forceExtValList_eq] at h00
    have ⟨hEx0, hWf0⟩ := stepKgUninitOps_exact_wf rfl hWfInit hE0
    set a1 := ([43, 39, 37, 45, 50, 27, 53, 32, 47, 30, 71, 58] : List VarId).map (extEnvGet e0)
    cases hE1a : stepKgUninitOps kgExtCfg bases kgSymMap kgAllocaMap ((kgBlk 1).ops.take 6) a1.reverse s0 with
    | none => rw [hE1a] at h00; cases h00
    | some p1a =>
      rcases p1a with ⟨e1a, s1a⟩; rw [hE1a] at h00; dsimp only at h00
      rcases hP1 : partitionSegs 10704 12240 s1a with ⟨p1L, p1M, p1R⟩
      rw [hP1] at h00; dsimp only at h00
      set s1b := p1L ++ [.zero 10704 1536] ++ p1R
      have h00_props : extEnvAllExact a1.reverse = true ∧
          ([14, 13, 12] : List VarId).map (extEnvGet e1a) = [.ptr 0 10704, .val (.int .w64 0#64), .val (.int .w64 1536#64)] ∧
          segsRangeB 10704 p1M 12240 = true := by
        split at h00; · cases h00
        split at h00; · cases h00
        split at h00; · cases h00
        simp only [Option.some.injEq, Prod.mk.injEq] at h00
        rcases h00 with ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
      have hExA1 : extEnvAllExact a1 = true := by
        rw [extEnvAllExact_eq_all] at h00_props ⊢; simpa [List.all_reverse] using h00_props.1
      have ⟨hEx1a, hWf1a⟩ := stepKgUninitOps_exact_wf h00_props.1 hWf0 hE1a
      have hP1Wf := partitionSegs_wf 10704 12240 hWf1a
      rw [hP1] at hP1Wf; rcases hP1Wf with ⟨hP1W1, hP1WM, hP1W2⟩
      have hWf1b : ∀ s ∈ s1b, s.wf := fun s hs => by
        simp only [s1b, List.mem_append, List.mem_singleton] at hs
        rcases hs with (h | rfl) | h
        · exact hP1W1 s h
        · dsimp [StackSeg.wf]; decide
        · exact hP1W2 s h
      -- 1. Step b0 -> b1[0..5] -> memset(10704, 0, 1536)
      refine arm64WpPromotedBlock_of_wpBlockTerm_kept25440 ?_
      refine wpBlockTerm_enter_arm64 (kgBlk_getElem? 0 rfl) ?_
      rw [show ptsToUninit (ab 0) 25440 = interpStackSegs (ab 0) [.uninit 0 25440] by simp [interpStackSegs, StackSeg.interp, AtomSep.sepConj_emp],
          show ([.int .w64 outPtr, .int .w64 seedPtr] : List Val).reverse = ([.val (.int .w64 seedPtr), .val (.int .w64 outPtr)] : List ExtVal).map (ExtVal.eval bases) from rfl,
          show (kgBlk 0).ops = (kgBlk 0).ops ++ [] from (List.append_nil _).symm]
      refine wpOps_of_stepKgUninitOps (bases := bases) (fun _ => hAlign)
        (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx) rfl hWfInit hE0 ?_
      have hTerm0 : (kgBlk 0).term = .br 1 [43, 39, 37, 45, 50, 27, 53, 32, 47, 30, 71, 58] := rfl
      simp only [wpOps, hTerm0, wpTerm]
      refine wpBlockTerm_enter_arm64 (kgBlk_getElem? 1 rfl) ?_
      have hB1Split : (kgBlk 1).ops =
          ((kgBlk 1).ops.take 6) ++ (Op.call 0 1 [14, 13, 12] ::
           (((kgBlk 1).ops.drop 7).take 8) ++ (Op.call 1 1 [2, 0, 4] ::
            (((kgBlk 1).ops.drop 16).take 23) ++ (Op.call 0 1 [12, 8, 3] ::
             (((kgBlk 1).ops.drop 40).take 29) ++ (Op.call 2 1 [13, 11, 10] ::
              [Op.pure (.allocaAddr 0 21104) []] ++ (kgBlk 1).ops.drop 71)))) := rfl
      rw [hB1Split]
      have hA1Rev : (envGetList (e0.map (ExtVal.eval bases)) [43, 39, 37, 45, 50, 27, 53, 32, 47, 30, 71, 58]).reverse =
          a1.reverse.map (ExtVal.eval bases) := by
        have hM := MlKemV5SymEngine.extEnvGetList_matches (MlKemV5SymEngine.extEnvMatches_map_eval (bases := bases) hEx0)
          [43, 39, 37, 45, 50, 27, 53, 32, 47, 30, 71, 58]
        rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval hExA1 hM, List.map_reverse]
      rw [hA1Rev]
      refine wpOps_of_stepKgUninitOps (bases := bases) (fun _ => hAlign)
        (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx) h00_props.1 hWf0 hE1a ?_
      have hArgs1 : envGetList (e1a.map (ExtVal.eval bases)) [14, 13, 12] =
          [.int .w64 (ab 0 + BitVec.ofNat 64 10704), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 1536)] := by
        have hM := MlKemV5SymEngine.extEnvGetList_matches (MlKemV5SymEngine.extEnvMatches_map_eval (bases := bases) hEx1a) [14, 13, 12]
        rw [h00_props.2.1] at hM; rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hM]; rfl
      refine wpOps_call_memset_segs hBase hMemset (lo := 10704) (n := 1536) (by decide) (by decide)
        hArgs1 hWf1a (by rw [hP1]; exact segsContig_of_wf_rangeB hP1WM h00_props.2.2) fun ret1 => ?_
      dsimp only; rw [hP1]
      -- 2. b1[7..14] -> memcpy(8656, 10704, 2048)
      have h01 := p1aUninitOk_holds (ab 0) seedPtr outPtr envCtx ret1 zVal zVal []
      unfold p1aUninitEval at h01
      rw [hE0] at h01; dsimp only at h01; rw [forceExtValList_eq, hE1a] at h01; dsimp only at h01; rw [hP1] at h01; dsimp only at h01
      cases hE1c : stepKgUninitOps kgExtCfg bases kgSymMap kgAllocaMap (((kgBlk 1).ops.drop 7).take 8) (.val ret1 :: e1a) s1b with
      | none => rw [hE1c] at h01; cases h01
      | some p1c =>
        rcases p1c with ⟨e1c, s1c⟩; rw [hE1c] at h01; dsimp only at h01
        rcases hP2S : partitionSegs 10704 12752 s1c with ⟨p2SL, p2SM, p2SR⟩
        rcases hP2D : partitionSegs 8656 10704 p2SL with ⟨p2DL, p2DM, p2DR⟩
        rw [hP2S] at h01; dsimp only at h01; rw [hP2D] at h01; dsimp only at h01
        have h01_props : ([2, 0, 4] : List VarId).map (extEnvGet e1c) = [.ptr 0 8656, .ptr 0 10704, .val (.int .w64 2048#64)] ∧
            segsRangeB 10704 p2SM 12752 = true ∧ segsAllInit p2SM = true ∧ segsRangeB 8656 p2DM 10704 = true := by
          split at h01; · cases h01
          split at h01; · cases h01
          simp only [Option.some.injEq, Prod.mk.injEq] at h01
          rcases h01 with ⟨_, _, _, h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
        have hEx1b : extEnvAllExact (.val ret1 :: e1a) = true := by simp [extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1a]
        have ⟨hEx1c, hWf1c⟩ := stepKgUninitOps_exact_wf hEx1b hWf1b hE1c
        have hP2SWf := partitionSegs_wf 10704 12752 hWf1c
        rw [hP2S] at hP2SWf; rcases hP2SWf with ⟨hP2SW1, hP2SWM, hP2SW2⟩
        have hP2DWf := partitionSegs_wf 8656 10704 hP2SW1
        rw [hP2D] at hP2DWf; rcases hP2DWf with ⟨hP2DW1, hP2DWM, hP2DW2⟩
        rw [show ret1 :: e1a.map (ExtVal.eval bases) = ((.val ret1 :: e1a) : List ExtVal).map (ExtVal.eval bases) from rfl]
        refine wpOps_of_stepKgUninitOps (bases := bases) (fun _ => hAlign)
          (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx) hEx1b hWf1b hE1c ?_
        have hArgs2 : envGetList (e1c.map (ExtVal.eval bases)) [2, 0, 4] =
            [.int .w64 (ab 0 + BitVec.ofNat 64 8656), .int .w64 (ab 0 + BitVec.ofNat 64 10704), .int .w64 (BitVec.ofNat 64 2048)] := by
          have hM := MlKemV5SymEngine.extEnvGetList_matches (MlKemV5SymEngine.extEnvMatches_map_eval (bases := bases) hEx1c) [2, 0, 4]
          rw [h01_props.1] at hM; rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hM]; rfl
        refine wpOps_call_memcpy_init_left hBase hMemcpy (dstLo := 8656) (srcLo := 10704) (n := 2048)
          (by decide) (by decide) (by decide) hArgs2 hWf1c
          (by rw [hP2S]; exact segsContig_of_wf_rangeB hP2SWM h01_props.2.1)
          (by rw [hP2S]; exact h01_props.2.2.1) (by rw [hP2S]; exact hP2SW1)
          (by rw [hP2S, hP2D]; exact segsContig_of_wf_rangeB hP2DWM h01_props.2.2.2) fun ret2 cpBs hCpLen => ?_
        dsimp only; rw [hP2S, hP2D]
        -- 3. b1[16..38] -> memset(10704, 0, 10240)
        set s1d := (p2DL ++ [.init 8656 2048 cpBs] ++ p2DR) ++ [.init 10704 2048 cpBs] ++ p2SR
        have hWf1d : ∀ s ∈ s1d, s.wf := fun s hs => by
          simp only [s1d, List.mem_append, List.mem_singleton] at hs
          rcases hs with (((h | rfl) | h) | rfl) | h
          · exact hP2DW1 s h
          · exact ⟨hCpLen, by decide⟩
          · exact hP2DW2 s h
          · exact ⟨hCpLen, by decide⟩
          · exact hP2SW2 s h
        have h02 := p1aUninitOk_holds (ab 0) seedPtr outPtr envCtx ret1 ret2 zVal cpBs
        unfold p1aUninitEval at h02
        rw [hE0] at h02; dsimp only at h02; rw [forceExtValList_eq, hE1a] at h02; dsimp only at h02
        rw [hP1] at h02; dsimp only at h02; rw [hE1c] at h02; dsimp only at h02
        rw [hP2S] at h02; dsimp only at h02; rw [hP2D] at h02; dsimp only at h02
        cases hE1e : stepKgUninitOps kgExtCfg bases kgSymMap kgAllocaMap (((kgBlk 1).ops.drop 16).take 23) (.val ret2 :: e1c) s1d with
        | none => rw [hE1e] at h02; cases h02
        | some p1e =>
          rcases p1e with ⟨e1e, s1e⟩; rw [hE1e] at h02; dsimp only at h02
          rcases hP3 : partitionSegs 10704 20944 s1e with ⟨p3L, p3M, p3R⟩
          rw [hP3] at h02; dsimp only at h02
          set s1f := p3L ++ [.zero 10704 10240] ++ p3R
          have h02_props : ([12, 8, 3] : List VarId).map (extEnvGet e1e) = [.ptr 0 10704, .val (.int .w64 0#64), .val (.int .w64 10240#64)] ∧
              segsRangeB 10704 p3M 20944 = true := by
            split at h02; · cases h02
            simp only [Option.some.injEq, Prod.mk.injEq] at h02
            rcases h02 with ⟨_, _, _, _, _, _, _, h1, h2, _⟩; exact ⟨h1, h2⟩
          have hEx1d : extEnvAllExact (.val ret2 :: e1c) = true := by simp [extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1c]
          have ⟨hEx1e, hWf1e⟩ := stepKgUninitOps_exact_wf hEx1d hWf1d hE1e
          have hP3Wf := partitionSegs_wf 10704 20944 hWf1e
          rw [hP3] at hP3Wf; rcases hP3Wf with ⟨hP3W1, hP3WM, hP3W2⟩
          have hWf1f : ∀ s ∈ s1f, s.wf := fun s hs => by
            simp only [s1f, List.mem_append, List.mem_singleton] at hs
            rcases hs with (h | rfl) | h
            · exact hP3W1 s h
            · dsimp [StackSeg.wf]; decide
            · exact hP3W2 s h
          rw [show ret2 :: e1c.map (ExtVal.eval bases) = ((.val ret2 :: e1c) : List ExtVal).map (ExtVal.eval bases) from rfl]
          refine wpOps_of_stepKgUninitOps (bases := bases) (fun _ => hAlign)
            (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx) hEx1d hWf1d hE1e ?_
          have hArgs3 : envGetList (e1e.map (ExtVal.eval bases)) [12, 8, 3] =
              [.int .w64 (ab 0 + BitVec.ofNat 64 10704), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 10240)] := by
            have hM := MlKemV5SymEngine.extEnvGetList_matches (MlKemV5SymEngine.extEnvMatches_map_eval (bases := bases) hEx1e) [12, 8, 3]
            rw [h02_props.1] at hM; rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hM]; rfl
          refine wpOps_call_memset_segs hBase hMemset (lo := 10704) (n := 10240) (by decide) (by decide)
            hArgs3 hWf1e (by rw [hP3]; exact segsContig_of_wf_rangeB hP3WM h02_props.2) fun ret3 => ?_
          dsimp only; rw [hP3]
          -- 4. b1[40..68] -> keccak2_72_06(23504, 21072, 2384)
          have h03 := p1aUninitOk_holds (ab 0) seedPtr outPtr envCtx ret1 ret2 ret3 cpBs
          unfold p1aUninitEval at h03
          rw [hE0] at h03; dsimp only at h03; rw [forceExtValList_eq, hE1a] at h03; dsimp only at h03
          rw [hP1] at h03; dsimp only at h03; rw [hE1c] at h03; dsimp only at h03
          rw [hP2S] at h03; dsimp only at h03; rw [hP2D] at h03; dsimp only at h03
          rw [hE1e] at h03; dsimp only at h03; rw [hP3] at h03; dsimp only at h03
          cases hE1g : stepKgUninitOps kgExtCfg bases kgSymMap kgAllocaMap (((kgBlk 1).ops.drop 40).take 29) (.val ret3 :: e1e) s1f with
          | none => rw [hE1g] at h03; cases h03
          | some p1g =>
            rcases p1g with ⟨e1g, s1g⟩; rw [hE1g] at h03; dsimp only at h03
            rcases hPA : partitionSegs 23504 23536 s1g with ⟨pAL, pAM, pAR⟩
            rcases hPB : partitionSegs 21072 21136 pAL with ⟨pBL, pBM, pBR⟩
            rcases hPC : partitionSegs 2384 2448 pBL with ⟨pCL, pCM, pCR⟩
            rw [hPA] at h03; dsimp only at h03; rw [hPB] at h03; dsimp only at h03; rw [hPC] at h03; dsimp only at h03
            set s1h := ((pCL ++ [.init 2384 64 g] ++ pCR) ++ [.init 21072 64 g] ++ pBR) ++ [.init 23504 32 (p1aSlBs seedPtr)] ++ pAR
            have h03_props : ([13, 11, 10] : List VarId).map (extEnvGet e1g) = [.ptr 0 23504, .ptr 0 21072, .ptr 0 2384] ∧
                segsRangeB 23504 pAM 23536 = true ∧ collectInitBytes pAM = some (p1aSlBs seedPtr) ∧
                segsRangeB 21072 pBM 21136 = true ∧ pCM = [.uninit 2384 64] ∧
                segsRangeB 0 pCL 2384 = true ∧ segsRangeB 2448 pCR 21072 = true ∧
                segsRangeB 21136 pBR 23504 = true ∧ segsRangeB 23536 pAR 25440 = true ∧
                findInitSeg 32 8 pCL = some (Val.encodeLE .w64 (.int .w64 (ab 0 + 20944#64))) ∧
                findInitSeg 40 8 pCL = some (Val.encodeLE .w64 (.int .w64 seedPtr)) ∧
                findInitSeg 48 8 pCL = some (Val.encodeLE .w64 (.int .w64 outPtr)) ∧
                findInitSeg 56 8 pCL = some (Val.encodeLE .w64 (.int .w64 (ab 0 + 18896#64))) ∧
                findInitSeg 152 8 pCL = some (Val.encodeLE .w64 (.int .w64 (ab 0 + 21336#64))) ∧
                findInitSeg 20944 16 pCR = some (Val.encodeLE .w128 (.v128 0#128)) ∧
                findInitSeg 20960 16 pCR = some (Val.encodeLE .w128 (.v128 0#128)) := by
              simp only [Option.some.injEq, Prod.mk.injEq] at h03
              rcases h03 with ⟨_, _, _, _, _, _, _, _, _,
                h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
              exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
            have hEx1f : extEnvAllExact (.val ret3 :: e1e) = true := by simp [extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1e]
            have ⟨hEx1g, hWf1g⟩ := stepKgUninitOps_exact_wf hEx1f hWf1f hE1g
            have hPAWf := partitionSegs_wf 23504 23536 hWf1g; rw [hPA] at hPAWf; rcases hPAWf with ⟨hPAW1, hPAWM, hPAW2⟩
            have hPBWf := partitionSegs_wf 21072 21136 hPAW1; rw [hPB] at hPBWf; rcases hPBWf with ⟨hPBW1, hPBWM, hPBW2⟩
            have hPCWf := partitionSegs_wf 2384 2448 hPBW1; rw [hPC] at hPCWf; rcases hPCWf with ⟨hPCW1, _, hPCW2⟩
            rw [show ret3 :: e1e.map (ExtVal.eval bases) = ((.val ret3 :: e1e) : List ExtVal).map (ExtVal.eval bases) from rfl]
            refine wpOps_of_stepKgUninitOps (bases := bases) (fun _ => hAlign)
              (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx) hEx1f hWf1f hE1g ?_
            have hSlEq : p1aSlBs seedPtr = keccakSlicePairBytes seedPtr 32 seedPtr 32 := by
              simp [p1aSlBs, keccakSlicePairBytes, encodeLE_w64_eq_leBytes64, List.append_assoc, List.append_nil]
            have hArgs4 : envGetList (e1g.map (ExtVal.eval bases)) [13, 11, 10] =
                [.int .w64 (ab 0 + 23504#64), .int .w64 (ab 0 + 21072#64), .int .w64 (ab 0 + 2384#64)] := by
              have hM := MlKemV5SymEngine.extEnvGetList_matches (MlKemV5SymEngine.extEnvMatches_map_eval (bases := bases) hEx1g) [13, 11, 10]
              rw [h03_props.1] at hM; rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hM]; rfl
            rcases h03_props with ⟨_, hPAC, hPACol, hPBC, hPCO1, hPC1C, hPC2C, hPB2C, hPA2C,
              hF32, hF40, hF48, hF56, hF152, hF20944, hF20960⟩
            refine wpOps_call_keccak72_segs hSeedBnd hSeedLen hKeccak72 hArgs4 hWf1g
              (by rw [hPA]; exact segsContig_of_wf_rangeB hPAWM hPAC)
              (by rw [hPA]; exact hPACol) hSlEq (by rw [hPA]; exact hPAW1)
              (by rw [hPA, hPB]; exact segsContig_of_wf_rangeB hPBWM hPBC)
              (by rw [hPA, hPB]; exact hPBW1) (by rw [hPA, hPB, hPC]; exact hPCO1) fun ret4 => ?_
            dsimp only; rw [hPA, hPB, hPC]
            have hS1hC : segsContig 0 s1h 25440 :=
              segsContig_append (segsContig_append
                (segsContig_append (segsContig_append
                  (segsContig_append (segsContig_append (segsContig_of_wf_rangeB hPCW1 hPC1C) ⟨rfl, hGLen, by decide, rfl⟩)
                    (segsContig_of_wf_rangeB hPCW2 hPC2C))
                  ⟨rfl, hGLen, by decide, rfl⟩) (segsContig_of_wf_rangeB hPBW2 hPB2C))
                ⟨rfl, by simp [p1aSlBs, Val.encodeLE_length, MemW.bytes], by decide, rfl⟩)
                (segsContig_of_wf_rangeB hPAW2 hPA2C)
            have hWf1h : ∀ s ∈ s1h, s.wf := fun s hs => by
              simp only [s1h, List.mem_append, List.mem_singleton] at hs
              rcases hs with (((((h | rfl) | h) | rfl) | h) | rfl) | h
              · exact hPCW1 s h
              · exact ⟨hGLen, by decide⟩
              · exact hPCW2 s h
              · exact ⟨hGLen, by decide⟩
              · exact hPBW2 s h
              · exact ⟨by simp [p1aSlBs, Val.encodeLE_length, MemW.bytes], by decide⟩
              · exact hPAW2 s h
            -- 5. b1[70] + materialize all 25,440 bytes at b1[71]
            rw [show ret4 :: e1g.map (ExtVal.eval bases) = ((.val ret4 :: e1g) : List ExtVal).map (ExtVal.eval bases) from rfl]
            refine MlKemV5SymEngine.wpOps_of_stepUninitOps (ecfg := kgExtCfg) (bases := bases) (fun _ => hAlign)
              (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx)
              (by simp [extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1g]) hWf1h
              (senv' := .ptr 0 21104 :: .val ret4 :: e1g) (segs' := s1h) rfl ?_
            have hDrop71 : (kgBlk 1).ops.drop 71 = Op.load .w128 0 :: (kgBlk 1).ops.drop 72 := rfl
            rw [hDrop71]
            refine MlKemV5SymEngine.materializeStackSegs (ab 0) hS1hC (by decide) fun stack0 hLen0 hMatch0 => ?_
            rw [← hDrop71, show ab 0 + BitVec.ofNat 64 0 = ab 0 by bv_solve]
            have hMatchesApp : ∀ {l r : List StackSeg}, stackMatchesSegs 0 stack0 (l ++ r) →
                stackMatchesSegs 0 stack0 l ∧ stackMatchesSegs 0 stack0 r := by
              intro l r; induction l with
              | nil => intro h; exact ⟨trivial, h⟩
              | cons s t ih =>
                  cases s <;> intro h
                  · exact ih h
                  · have ⟨hl, hr⟩ := ih h.2; exact ⟨⟨h.1, hl⟩, hr⟩
                  · have ⟨hl, hr⟩ := ih h.2; exact ⟨⟨h.1, hl⟩, hr⟩
            have hM_A := (hMatchesApp hMatch0).1
            have hM_B := (hMatchesApp hM_A).1
            have hM_C := (hMatchesApp hM_B).1
            have hM_pCL_g := (hMatchesApp (hMatchesApp hM_C).1).1
            have hM_pCL := (hMatchesApp hM_pCL_g).1
            have hM_pCR := (hMatchesApp (hMatchesApp hM_C).1).2
            have hG21072 : (stack0.drop 21072).take 64 = g := by
              simpa [stackMatchesSegs] using ((hMatchesApp hM_C).2).1
            have hMatch0_pCL := hM_pCL
            have hMatch0_pCR := hM_pCR
            have hInG : SpillsMatch stack0 [(21072, g0), (21088, g1), (21104, g2), (21120, g3)] := by
              have hSub : ∀ off, off + 16 ≤ 64 → (stack0.drop (21072 + off)).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE g off)) := fun off hF => by
                rw [← MlKemV5SymEngine.slice_of_slice (o1 := 21072) (l1 := 64) hF, hG21072, encodeLE_w128_word128OfBytesLE (by omega)]
              intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl
              · exact ⟨by dsimp only; decide, hSub 0 (by decide)⟩
              · exact ⟨by dsimp only; decide, hSub 16 (by decide)⟩
              · exact ⟨by dsimp only; decide, hSub 32 (by decide)⟩
              · exact ⟨by dsimp only; decide, hSub 48 (by decide)⟩
            -- 6. Step b1[71..] + b2 -> b4 via ExtBuf!
            have h04 := p1aExtOk_holds (ab 0) seedPtr outPtr envCtx ret1 ret2 ret3 ret4 cpBs g0 g1 g2 g3 stack0
            unfold p1aExtEval at h04
            rw [hE0] at h04; dsimp only at h04; rw [forceExtValList_eq, hE1a] at h04; dsimp only at h04
            rw [hP1] at h04; dsimp only at h04; rw [hE1c] at h04; dsimp only at h04
            rw [hP2S] at h04; dsimp only at h04; rw [hP2D] at h04; dsimp only at h04
            rw [hE1e] at h04; dsimp only at h04; rw [hP3] at h04; dsimp only at h04
            rw [hE1g] at h04; dsimp only at h04
            set senv1h : List ExtVal := .ptr 0 21104 :: .val ret4 :: e1g
            cases hEB1 : stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk 1).ops.drop 71) senv1h
                (mkKgExtBuf (ab 0) none [(21072, g0), (21088, g1), (21104, g2), (21120, g3)] [] stack0 :: kgRoExtBufs envCtx) with
            | none => rw [hEB1] at h04; cases h04
            | some pb1 =>
              rcases pb1 with ⟨eB1, b1s⟩; cases b1s with
              | nil => rw [hEB1] at h04; cases h04
              | cons eb1 ro1 =>
                rw [hEB1] at h04; dsimp only at h04; rw [forceExtValList_eq] at h04
                set sargs2 := ([21, 25, 43, 20, 100, 99, 98, 97, 96, 0, 9, 7, 31, 5, 1] : List VarId).map (extEnvGet eB1)
                cases hEB2 : stepKgExtOps kgExtCfg kgSymMap kgAllocaMap (kgBlk 2).ops sargs2.reverse (eb1 :: ro1) with
                | none => rw [hEB2] at h04; cases h04
                | some pb2 =>
                  rcases pb2 with ⟨eB2, b2s⟩; cases b2s with
                  | nil => rw [hEB2] at h04; cases h04
                  | cons eb2 ro2 =>
                    rw [hEB2] at h04; dsimp only at h04; simp only [Option.some.injEq, Prod.mk.injEq] at h04
                    rcases h04 with ⟨hRo1, hB1Base, hB1Len, hB1Dq, hB1Cb,
                      hRo2, hB2Base, hB2Len, hB2Dq, hB2Cb, hB2Clob, hB2Args4, hB2Slots16, hB2Lk136, hB2Lk144⟩
                    rw [hRo1] at hEB1 hEB2; rw [hRo2] at hEB2
                    let Fseed : SepProp := ptsTo seedPtr dqSeed seed32 ∗ F
                    refine AtomSep.Entails.trans (show
                      (ptsTo (ab 0) .full stack0 ∗ (ptsTo seedPtr dqSeed seed32 ∗ KyberKgSampleRoCtx envCtx ∗ F)) ⊢
                      ptsTo (ab 0) .full stack0 ∗ (KyberKgSampleRoCtx envCtx ∗ Fseed) by
                      dsimp only [Fseed]; sep_perm) ?_
                    rw [show (kgBlk 1).ops.drop 71 = (kgBlk 1).ops.drop 71 ++ [] from (List.append_nil _).symm]
                    refine wpOps_kgExt_seg (F := Fseed) hAlign hLen0 hInG (cache8Match_nil _ _)
                      (MlKemV5SymEngine.extEnvMatches_map_eval (by simp [senv1h, extEnvAllExact, MlKemV5SymEngine.extValIsExact, hEx1g]))
                      hEB1 hB1Base hB1Len hB1Dq hB1Cb fun envB1 stack1 hEnvB1 _ _ hM1 => ?_
                    have hTerm1 : (kgBlk 1).term = .br 2 [21, 25, 43, 20, 100, 99, 98, 97, 96, 0, 9, 7, 31, 5, 1] := rfl
                    simp only [wpOps, hTerm1, wpTerm]
                    refine wpBlockTerm_enter_arm64 (kgBlk_getElem? 2 rfl) ?_
                    refine AtomSep.Entails.trans (by sep_perm :
                      (ptsTo (ab 0) .full stack1 ∗ (KyberKgSampleRoCtx envCtx ∗ Fseed)) ⊢
                      (ptsTo (ab 0) .full stack1 ∗ KyberKgSampleRoCtx envCtx) ∗ Fseed) ?_
                    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (interpBufMem_with_ro (ab 0) envCtx stack1)) ?_
                    rw [show (kgBlk 2).ops = (kgBlk 2).ops ++ [] from (List.append_nil _).symm]
                    refine MlKemV5SymEngine.wpOps_of_stepExtOpsFast_rel (bases := bases) (fun _ => hAlign)
                      (kgBasesFn_agree_with_ro (ab 0) envCtx eb1 hB1Base)
                      (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx) ((stepKgExtOps_eq _ _ _ _ _ _).symm.trans hEB2)
                      (by have hM := MlKemV5SymEngine.extEnvGetList_matches hEnvB1 [21, 25, 43, 20, 100, 99, 98, 97, 96, 0, 9, 7, 31, 5, 1]
                          exact List.forall₂_reverse_iff.mpr hM)
                      (kgExtBufsMatch_with_ro (ab 0) envCtx eb1 _ hM1) fun envB2 m2 hEnvB2 hM2 => ?_
                    rcases kgExtBufsMatch_ro_tail hB2Base hB2Dq hM2 with ⟨stack2, rfl, hM02⟩
                    have hLen2 : stack2.length = 25440 := by
                      rcases hM02 with ⟨_, hC, hL, _⟩; injection hC with _ _ hBsEq; subst hBsEq; omega
                    have hPres02 : ∀ lo n, allDisjoint p1aWrBoxes lo n = true → (stack2.drop lo).take n = (stack0.drop lo).take n :=
                      fun lo n hD => hM02.get_untouched hB2Cb (allDisjoint_of_clobInBoxes hB2Clob hD)
                    have hSp2 := spillsMatch_of_lookupSlot_eq hM02 hLen2 hB2Slots16
                    have hC8_2 := cache8Match_of_lookupSlot_eq hM02 hLen2 (outC8 := [(136, .ptr 0 23515), (144, .ptr 0 21083)])
                      rfl (by simp [hB2Lk136, hB2Lk144])
                    have hRhoWord : ∀ i < 4, word64OfBytesLE g (8 * i) = rhoWord64 rho i := fun i hi => by
                      have hB : ∀ k, k < 8 → g.getD (8 * i + k) 0#8 = rho.getD (8 * i + k) 0#8 := fun k hk => by
                        simp [rho, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 8 * i + k < 32)]
                      have hB0 : g.getD (8 * i) 0#8 = rho.getD (8 * i) 0#8 := by simpa using hB 0 (by omega)
                      simp only [rhoWord64, word64OfBytesLE, AsmCore.word32OfBytesLE]
                      rw [hB0, hB 1 (by omega), hB 2 (by omega), hB 3 (by omega),
                          show 8 * i + 4 + 3 = 8 * i + 7 by omega, show 8 * i + 4 + 2 = 8 * i + 6 by omega,
                          show 8 * i + 4 + 1 = 8 * i + 5 by omega,
                          hB 4 (by omega), hB 5 (by omega), hB 6 (by omega), hB 7 (by omega)]
                    have hExtLo : ∀ off, (word128OfBytesLE g off).extractLsb' 0 64 = word64OfBytesLE g off := fun off => by
                      simp only [word128OfBytesLE]; bv_solve
                    have hExtHi : ∀ off, (word128OfBytesLE g off).extractLsb' 64 64 = word64OfBytesLE g (off + 8) := fun off => by
                      simp only [word128OfBytesLE]; bv_solve
                    have hG0Lo : g0.extractLsb' 0 64 = rhoWord64 rho 0 := (hExtLo 0).trans (hRhoWord 0 (by omega))
                    have hG0Hi : g0.extractLsb' 64 64 = rhoWord64 rho 1 := (hExtHi 0).trans (hRhoWord 1 (by omega))
                    have hG1Lo : g1.extractLsb' 0 64 = rhoWord64 rho 2 := (hExtLo 16).trans (hRhoWord 2 (by omega))
                    have hG1Hi : g1.extractLsb' 64 64 = rhoWord64 rho 3 := (hExtHi 16).trans (hRhoWord 3 (by omega))
                    have hPrologue : KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack2 := {
                      len_eq := hLen2
                      rho_hi := by have h0 := (hSp2 (0, g1) (by simp [p1aOutSlots16])).2; rw [encodeLE_w128_word128OfBytesLE (by omega)] at h0; simpa [rho, List.drop_take] using h0
                      rho_lo := by have h16 := (hSp2 (16, g0) (by simp [p1aOutSlots16])).2; rw [encodeLE_w128_word128OfBytesLE (by omega)] at h16; simpa [rho, List.take_take] using h16
                      hdr_rhoPtr := by rw [hPres02 32 8 (by decide), findInitSeg_sound hMatch0_pCL hF32, encodeLE_w64_eq_leBytes64]
                      hdr_seedPtr := by rw [hPres02 40 8 (by decide), findInitSeg_sound hMatch0_pCL hF40, encodeLE_w64_eq_leBytes64]
                      hdr_outPtr := by rw [hPres02 48 8 (by decide), findInitSeg_sound hMatch0_pCL hF48, encodeLE_w64_eq_leBytes64]
                      hdr_tHatPtr := by rw [hPres02 56 8 (by decide), findInitSeg_sound hMatch0_pCL hF56, encodeLE_w64_eq_leBytes64]
                      cst_64 := (hSp2 (64, kgCst7Vec) (by simp [p1aOutSlots16])).2
                      cst_80 := (hSp2 (80, kgCst8Vec) (by simp [p1aOutSlots16])).2
                      cst_96 := (hSp2 (96, kgCst6Vec) (by simp [p1aOutSlots16])).2
                      cst_112 := (hSp2 (112, kgCst5Vec) (by simp [p1aOutSlots16])).2
                      ptr_136 := by simpa [ExtVal.eval, bases, kgBasesFn, encodeLE_w64_eq_leBytes64] using (hC8_2 (136, .ptr 0 23515) (by simp)).2.2
                      ptr_144 := by simpa [ExtVal.eval, bases, kgBasesFn, encodeLE_w64_eq_leBytes64] using (hC8_2 (144, .ptr 0 21083) (by simp)).2.2
                      ptr_152 := by rw [hPres02 152 8 (by decide), findInitSeg_sound hMatch0_pCL hF152, encodeLE_w64_eq_leBytes64]
                      cst_192 := (hSp2 (192, kgCst3Vec) (by simp [p1aOutSlots16])).2
                      rhoDup_208 := by simpa [kgDup64_1_eq, hG1Hi] using (hSp2 (208, kgDup64_1 g1) (by simp [p1aOutSlots16])).2
                      rhoDup_224 := by simpa [kgDup64_0_eq, hG1Lo] using (hSp2 (224, kgDup64_0 g1) (by simp [p1aOutSlots16])).2
                      rhoDup_240 := by simpa [kgDup64_1_eq, hG0Hi] using (hSp2 (240, kgDup64_1 g0) (by simp [p1aOutSlots16])).2
                      rhoDup_256 := by simpa [kgDup64_0_eq, hG0Lo] using (hSp2 (256, kgDup64_0 g0) (by simp [p1aOutSlots16])).2
                      zero_20944 := by
                        rw [hPres02 20944 32 (by decide), show (32 : Nat) = 16 + 16 from rfl, List.take_add, List.drop_drop,
                            findInitSeg_sound hMatch0_pCR hF20944, findInitSeg_sound hMatch0_pCR hF20960]; decide
                      sigma_20976 := by
                        rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add, List.drop_drop,
                            (hSp2 (20976, g2) (by simp [p1aOutSlots16])).2, (hSp2 (20992, g3) (by simp [p1aOutSlots16])).2,
                            encodeLE_w128_word128OfBytesLE (by omega), encodeLE_w128_word128OfBytesLE (by omega),
                            show (48 : Nat) = 32 + 16 from rfl, ← List.drop_drop, ← List.take_add]
                        exact List.take_of_length_le (by simp [hGLen])
                    }
                    have hTerm2 : (kgBlk 2).term = .br 4 [56, 54, 53, 52, 51, 50, 49, 48, 45, 44, 43] := rfl
                    simp only [wpOps, hTerm2, wpTerm]
                    have hArgs4Eq : envGetList envB2 [56, 54, 53, 52, 51, 50, 49, 48, 45, 44, 43] = b4EntryArgs (ab 0) envCtx 0 := by
                      have hM := MlKemV5SymEngine.extEnvGetList_matches hEnvB2 [56, 54, 53, 52, 51, 50, 49, 48, 45, 44, 43]
                      rw [hB2Args4] at hM; rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hM]
                      simp [b4EntryArgs, ExtVal.eval, bases, kgBasesFn]
                    rw [hArgs4Eq]
                    refine wpBlockTerm_of_arm64WpPromotedBlock_kept25440 hBase ?_
                    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (interpBufMem_with_ro_inv (ab 0) envCtx stack2)) ?_
                    refine AtomSep.Entails.trans (show
                      ((ptsTo (ab 0) .full stack2 ∗ KyberKgSampleRoCtx envCtx) ∗ Fseed) ⊢
                      ptsTo (ab 0) .full stack2 ∗ ptsTo seedPtr dqSeed seed32 ∗ KyberKgSampleRoCtx envCtx ∗ F by
                      dsimp only [Fseed]; sep_perm) ?_
                    exact hCont stack2 hPrologue

/-! ## 4. Unified Keccak-24 Loops `K0..K7` via `MlKemV5RejKeccak` -/

private def kParamToExtVal (passSyms : List ExtVal) (L : Nat → BitVec 128) :
    KeccakNeonPermute.KParamDesc → ExtVal
  | .lane k => .val (.v128 (L k))
  | .rcBase => .ptr 2 0
  | .rcOff => .val (.int .w64 0#64)
  | .abOff off => .ptr 0 off.toNat
  | .pass i => passSyms.getD i (.val (.int .w64 0#64))

private def kExitToExtVal (passSyms : List ExtVal) (L : Nat → BitVec 128) :
    KeccakNeonPermute.KExitDesc → ExtVal
  | .lane k => .val (.v128 (L k))
  | .rcBase => .ptr 2 0
  | .abOff off => .ptr 0 off.toNat
  | .pass i => passSyms.getD i (.val (.int .w64 0#64))

private theorem map_kParamToExtVal_eval (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (s0 s1 : KeccakState) (passSyms : List ExtVal) :
    ∀ (ps : List KeccakNeonPermute.KParamDesc),
      (ps.map (kParamToExtVal passSyms (fun k => KeccakNeonDefs.dualLane s0 s1 k))).map
        (ExtVal.eval (kgBasesFn ab0 envCtx)) =
      KeccakNeonPermute.evalLoopParams ab0 s0 s1 (envCtx.symAddr 4) 0#64
        (passSyms.map (ExtVal.eval (kgBasesFn ab0 envCtx))) ps
  | [] => rfl
  | p :: ps => by
      have ih := map_kParamToExtVal_eval ab0 envCtx s0 s1 passSyms ps
      cases p with
      | lane k => simp only [List.map_cons, kParamToExtVal, KeccakNeonPermute.evalLoopParams, ExtVal.eval, ih]
      | rcBase => simp only [List.map_cons, kParamToExtVal, KeccakNeonPermute.evalLoopParams, ExtVal.eval, kgBasesFn, ih]
      | rcOff => simp only [List.map_cons, kParamToExtVal, KeccakNeonPermute.evalLoopParams, ExtVal.eval, ih]
      | abOff off =>
          simp only [List.map_cons, kParamToExtVal, KeccakNeonPermute.evalLoopParams, ExtVal.eval, kgBasesFn, ih]
          by_cases h0 : off.toNat = 0
          · have hOff0 : off = 0#64 := BitVec.eq_of_toNat_eq h0; simp [hOff0]
          · simp [BitVec.ofNat_toNat]
      | pass i =>
          simp only [List.map_cons, kParamToExtVal, KeccakNeonPermute.evalLoopParams, ih]
          congr 1
          by_cases hi : i < passSyms.length
          · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
          · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega)]; rfl

private theorem map_kExitToExtVal_eval (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (s0 s1 : KeccakState) (passSyms : List ExtVal) :
    ∀ (es : List KeccakNeonPermute.KExitDesc),
      (es.map (kExitToExtVal passSyms (fun k => KeccakNeonDefs.dualLane s0 s1 k))).map
        (ExtVal.eval (kgBasesFn ab0 envCtx)) =
      KeccakNeonPermute.evalLoopExitArgs ab0 s0 s1 (envCtx.symAddr 4)
        (passSyms.map (ExtVal.eval (kgBasesFn ab0 envCtx))) es
  | [] => rfl
  | e :: es => by
      have ih := map_kExitToExtVal_eval ab0 envCtx s0 s1 passSyms es
      cases e with
      | lane k => simp only [List.map_cons, kExitToExtVal, KeccakNeonPermute.evalLoopExitArgs, ExtVal.eval, ih]
      | rcBase => simp only [List.map_cons, kExitToExtVal, KeccakNeonPermute.evalLoopExitArgs, ExtVal.eval, kgBasesFn, ih]
      | abOff off =>
          simp only [List.map_cons, kExitToExtVal, KeccakNeonPermute.evalLoopExitArgs, ExtVal.eval, kgBasesFn, ih]
          by_cases h0 : off.toNat = 0
          · have hOff0 : off = 0#64 := BitVec.eq_of_toNat_eq h0; simp [hOff0]
          · simp [BitVec.ofNat_toNat]
      | pass i =>
          simp only [List.map_cons, kExitToExtVal, KeccakNeonPermute.evalLoopExitArgs, ih]
          congr 1
          by_cases hi : i < passSyms.length
          · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
          · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega)]; rfl

private structure KgKeccakMeta (Ctx : Type) where
  bEntry : BlockId
  bExit : BlockId
  wrSlots : List (Nat × Nat)
  loopSpillIdx : List (Nat × Nat)
  exitSpillIdx : List (Nat × Nat)
  params : List KeccakNeonPermute.KParamDesc
  exitArgs : List KeccakNeonPermute.KExitDesc
  passSyms : Ctx → List ExtVal

private def KgKeccakMeta.toCfg {Ctx : Type} (M : KgKeccakMeta Ctx) : MlKemV5RejKeccak.KeccakLoopCfg :=
  MlKemV5RejKeccak.KeccakLoopCfg.ofSpills M.params M.loopSpillIdx M.exitSpillIdx (M.wrSlots.map Prod.fst) M.exitArgs

private def KgKeccakMeta.loopSpills {Ctx : Type} (M : KgKeccakMeta Ctx) (L : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  M.loopSpillIdx.map fun p => (p.1, L p.2)

private def KgKeccakMeta.exitSpills {Ctx : Type} (M : KgKeccakMeta Ctx) (L : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  M.exitSpillIdx.map fun p => (p.1, L p.2)

private def KgKeccakMeta.loopSArgs {Ctx : Type} (M : KgKeccakMeta Ctx) (ctx : Ctx) (L : Nat → BitVec 128) : List ExtVal :=
  M.params.map (kParamToExtVal (M.passSyms ctx) L)

private def KgKeccakMeta.exitSArgs {Ctx : Type} (M : KgKeccakMeta Ctx) (ctx : Ctx) (L : Nat → BitVec 128) : List ExtVal :=
  M.exitArgs.map (kExitToExtVal (M.passSyms ctx) L)

private abbrev KgKeccakStmt {Ctx : Type} (M : KgKeccakMeta Ctx) (ctx : Ctx)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (Stop : StepOutcome → BufMem → Prop) (rs : RegEnv)
    (s0 s1 : KeccakState) (stack : List (BitVec 8)) : Prop :=
  stack.length = 25440 →
  SpillsMatch stack (M.loopSpills (fun k => KeccakNeonDefs.dualLane s0 s1 k)) →
  (∀ stack', stack'.length = 25440 →
    (∀ lo n, allDisjoint M.wrSlots lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
    SpillsMatch stack' (M.exitSpills (fun k => KeccakNeonDefs.dualLane (keccakF1600 s0) (keccakF1600 s1) k)) →
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop M.bExit
      ((M.exitSArgs ctx (fun k => KeccakNeonDefs.dualLane (keccakF1600 s0) (keccakF1600 s1) k)).map
        (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) →
  BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop M.bEntry
    ((M.loopSArgs ctx (fun k => KeccakNeonDefs.dualLane s0 s1 k)).map
      (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
    rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem

private theorem bufReaches_kgKeccak_of_check {Ctx : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (M : KgKeccakMeta Ctx) (ctx : Ctx)
    (hChk : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5KyberKg_l1 M.bEntry M.bExit 25440 M.toCfg = true)
    (hInCov : M.toCfg.inSlots.all (fun p => match p.2 with | none => true | some k => M.loopSpillIdx.contains (p.1.toNat, k)) = true)
    (hOutCov : M.exitSpillIdx.all (fun p => Nat.ble (p.1 + 16) 25440 && M.toCfg.outSlots.contains (BitVec.ofNat 64 p.1, some p.2)) = true)
    (hWrCov : (M.toCfg.slots.map Prod.fst).all (fun o => M.wrSlots.contains (o, 16)) = true)
    (s0 s1 : KeccakState) (stack : List (BitVec 8)) :
    KgKeccakStmt M ctx envCtx cfg ab Stop rs s0 s1 stack := by
  intro hLen hIn hCont
  dsimp only [KgKeccakMeta.loopSArgs]
  rw [map_kParamToExtVal_eval (ab 0) envCtx s0 s1 (M.passSyms ctx) M.params]
  refine MlKemV5RejKeccak.bufReaches_keccak24_of_check M.toCfg hChk (stkIdx := 0) (rcIdx := 2)
    (by decide) (by decide) hLen ?_ rfl rfl ?_
  · intro p hp k hk
    have hMem := List.all_eq_true.mp hInCov p hp
    rw [hk, List.contains_iff_mem] at hMem
    have ⟨_, hSl⟩ := hIn (p.1.toNat, KeccakNeonDefs.dualLane s0 s1 k) (List.mem_map.mpr ⟨(p.1.toNat, k), hMem, rfl⟩)
    simpa [encodeLE_w128_eq_leBytes128] using hSl
  · intro stack' hLen' hOutSlots hPresByte
    have hPres : ∀ lo n, allDisjoint M.wrSlots lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n := by
      intro lo n hDisj
      refine MlKemV5SymEngine.list_slice_eq_of_getElem? fun j hjLo hjHi => hPresByte j fun o ho => ?_
      have hMemWr : (o, 16) ∈ M.wrSlots := List.contains_iff_mem.mp (List.all_eq_true.mp hWrCov o ho)
      have hD := (MlKemV5SymEngine.disjointRange_iff lo n o 16).mp (List.all_eq_true.mp hDisj (o, 16) hMemWr)
      omega
    have hOut : SpillsMatch stack' (M.exitSpills (fun k => KeccakNeonDefs.dualLane (keccakF1600 s0) (keccakF1600 s1) k)) := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hQ := List.all_eq_true.mp hOutCov q hq
      simp only [Bool.and_eq_true, Nat.ble_eq, List.contains_iff_mem] at hQ
      have hSl := hOutSlots (BitVec.ofNat 64 q.1, some q.2) hQ.2 q.2 rfl
      have hToNat : (BitVec.ofNat 64 q.1).toNat = q.1 := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [hToNat, ← encodeLE_w128_eq_leBytes128] at hSl
      exact ⟨hQ.1, hSl⟩
    have hExitEq := map_kExitToExtVal_eval (ab 0) envCtx (keccakF1600 s0) (keccakF1600 s1) (M.passSyms ctx) M.exitArgs
    change BufReaches _ _ _ _ _ _ (KeccakNeonPermute.evalLoopExitArgs _ _ _ _ _ M.exitArgs) _ _ _
    rw [← hExitEq]
    exact hCont stack' hLen' hPres hOut

private def kgKPass1 (c : BitVec 64) : List ExtVal :=
  [.val (.int .w64 544#64), .val (.int .w64 256#64), .val (.int .w64 c)]

private def kgKCommonParamPrefix : List KeccakNeonPermute.KParamDesc :=
  [.rcOff, .abOff 2384#64, .rcBase, .abOff 21072#64, .abOff 25040#64, .abOff 23504#64,
   .abOff 23768#64, .abOff 25504#64, .pass 0, .abOff 23515#64, .pass 1, .pass 2]

private def kgKCommonExitPrefix : List KeccakNeonPermute.KExitDesc :=
  [.abOff 2384#64, .rcBase, .abOff 21072#64, .abOff 25040#64, .abOff 23504#64,
   .abOff 23768#64, .abOff 25504#64, .pass 0, .abOff 23515#64, .pass 1, .pass 2]

private def k0Meta : KgKeccakMeta (BitVec 64) where
  bEntry := 5; bExit := 9
  wrSlots := [(2000, 16), (1488, 16), (1504, 16), (1472, 16), (2368, 16), (1648, 16), (1616, 16), (2304, 16), (1520, 16), (1632, 16)]
  loopSpillIdx := [(2000, 4)]
  exitSpillIdx := [(1472, 1), (1488, 6), (1504, 3), (2000, 4)]
  params := [.rcOff, .abOff 2384#64, .rcBase, .abOff 21072#64, .abOff 25040#64, .abOff 23504#64,
    .abOff 23768#64, .abOff 25504#64, .lane 0, .pass 0, .abOff 23515#64, .pass 1, .pass 2] ++
    ([19, 2, 3, 8, 7, 11, 14, 13, 10, 22, 23, 24, 5, 15, 6, 1, 20, 18, 12, 21, 9, 17, 16].map .lane)
  exitArgs := [.abOff 2384#64, .rcBase, .abOff 21072#64, .abOff 25040#64, .abOff 23504#64,
    .abOff 23768#64, .abOff 25504#64, .lane 0, .pass 0, .abOff 23515#64, .pass 1, .pass 2] ++
    ([19, 2, 8, 7, 11, 14, 13, 10, 22, 23, 24, 5, 15, 20, 18, 12, 21, 9, 17, 16].map .lane)
  passSyms := kgKPass1

private def k1Meta : KgKeccakMeta (BitVec 64) where
  bEntry := 10; bExit := 14
  wrSlots := [(1312, 16), (1296, 16), (1440, 16), (1840, 16), (2368, 16), (2272, 16), (1952, 16), (1584, 16), (1600, 16), (1456, 16), (1568, 16)]
  loopSpillIdx := [(1840, 4)]
  exitSpillIdx := [(1296, 5), (1312, 6), (1440, 1), (1840, 4)]
  params := kgKCommonParamPrefix ++ ([0, 3, 9, 8, 13, 14, 18, 10, 7, 20, 23, 24, 5, 6, 1, 15, 11, 21, 2, 16, 12, 22, 17, 19].map .lane)
  exitArgs := kgKCommonExitPrefix ++ ([0, 3, 9, 8, 13, 14, 18, 10, 7, 20, 23, 24, 15, 11, 21, 2, 16, 12, 22, 17, 19].map .lane)
  passSyms := kgKPass1

private def k2Meta : KgKeccakMeta (BitVec 64) where
  bEntry := 15; bExit := 19
  wrSlots := [(1552, 16), (1248, 16), (1216, 16), (1232, 16), (2368, 16), (1984, 16), (1264, 16), (2304, 16), (1280, 16), (1424, 16), (1408, 16)]
  loopSpillIdx := [(1552, 4)]
  exitSpillIdx := [(1216, 1), (1232, 2), (1248, 3), (1552, 4)]
  params := kgKCommonParamPrefix ++ ([2, 8, 9, 18, 15, 14, 17, 0, 13, 23, 24, 5, 22, 6, 20, 16, 11, 21, 7, 12, 3, 1, 19, 10].map .lane)
  exitArgs := kgKCommonExitPrefix ++ ([2, 8, 9, 18, 15, 14, 17, 0, 13, 23, 24, 5, 22, 6, 20, 16, 11, 21, 7, 12, 3, 1, 19, 10].map .lane)
  passSyms := kgKPass1

private def k3Meta : KgKeccakMeta (BitVec 64) where
  bEntry := 20; bExit := 24
  wrSlots := [(1760, 16), (2368, 16), (1680, 16), (2288, 16), (2352, 16), (2304, 16), (2336, 16), (2320, 16), (1776, 16), (2256, 16), (1984, 16), (1792, 16), (1808, 16), (1744, 16)]
  loopSpillIdx := []
  exitSpillIdx := [(1680, 5), (1760, 6), (2288, 3), (2352, 2), (2368, 4)]
  params := kgKCommonParamPrefix ++ ([2, 1, 9, 11, 10, 14, 17, 6, 13, 23, 24, 5, 22, 7, 4, 12, 16, 19, 21, 20, 8, 15, 3, 0, 18].map .lane)
  exitArgs := kgKCommonExitPrefix ++ ([1, 9, 11, 10, 14, 17, 13, 23, 24, 22, 7, 12, 16, 19, 21, 20, 8, 15, 0, 18].map .lane)
  passSyms := kgKPass1

private def k4Meta : KgKeccakMeta (BitVec 64) where
  bEntry := 25; bExit := 29
  wrSlots := [(1920, 16), (1824, 16), (1936, 16), (1536, 16), (1200, 16), (2272, 16), (2336, 16), (2320, 16), (1360, 16), (1344, 16), (1328, 16), (1392, 16), (1376, 16)]
  loopSpillIdx := [(1536, 3), (1824, 8), (1920, 9), (1936, 4)]
  exitSpillIdx := [(1200, 1), (1536, 3), (1824, 8), (1920, 9), (1936, 4)]
  params := kgKCommonParamPrefix ++ ([2, 14, 7, 12, 11, 0, 1, 24, 19, 5, 6, 21, 13, 23, 18, 17, 10, 20, 15, 22, 16].map .lane)
  exitArgs := kgKCommonExitPrefix ++ ([2, 14, 7, 12, 11, 0, 1, 24, 19, 5, 6, 21, 13, 23, 18, 17, 10, 20, 15, 22, 16].map .lane)
  passSyms := kgKPass1

private def k5Meta : KgKeccakMeta (BitVec 64) where
  bEntry := 30; bExit := 34
  wrSlots := [(2192, 16), (1856, 16), (1712, 16), (2224, 16), (2176, 16), (2336, 16), (1888, 16), (2160, 16), (2272, 16), (2320, 16), (2240, 16), (1952, 16), (1696, 16), (2208, 16), (1904, 16), (1728, 16), (1872, 16)]
  loopSpillIdx := [(1712, 12), (1856, 15), (1888, 7), (2160, 3), (2176, 5), (2192, 13), (2224, 6), (2336, 4)]
  exitSpillIdx := [(1712, 12), (1856, 15), (1888, 7), (2160, 3), (2176, 5), (2192, 13), (2224, 6), (2336, 4)]
  params := [.rcOff, .abOff 2384#64, .rcBase, .abOff 21072#64, .abOff 25040#64, .abOff 23504#64,
    .abOff 23768#64, .abOff 25504#64, .pass 0, .abOff 23515#64, .pass 1, .lane 9, .pass 2] ++
    ([14, 8, 2, 10, 11, 21, 24, 18, 23, 19, 20, 0, 16, 22, 17, 1].map .lane)
  exitArgs := [.abOff 2384#64, .rcBase, .abOff 21072#64, .abOff 25040#64, .abOff 23504#64,
    .abOff 23768#64, .abOff 25504#64, .pass 0, .abOff 23515#64, .pass 1, .lane 9, .pass 2] ++
    ([14, 8, 2, 10, 11, 21, 24, 18, 23, 19, 20, 0, 16, 22, 17, 1].map .lane)
  passSyms := kgKPass1

private def k6Meta : KgKeccakMeta (BitVec 64 × BitVec 64) where
  bEntry := 89; bExit := 93
  wrSlots := [(2032, 16), (2368, 16), (2352, 16), (2304, 16), (2048, 16), (2000, 16), (2288, 16), (2128, 16), (2256, 16), (2096, 16), (2144, 16), (2112, 16)]
  loopSpillIdx := [(2032, 15)]
  exitSpillIdx := [(2032, 15), (2048, 1), (2352, 2), (2368, 4)]
  params := [.pass 3, .rcOff, .abOff 2384#64, .rcBase, .abOff 25040#64, .abOff 23504#64,
    .abOff 23768#64, .abOff 25504#64, .pass 0, .abOff 23515#64, .pass 1, .lane 0, .pass 2] ++
    ([8, 20, 3, 16, 24, 13, 2, 17, 14, 7, 19, 22, 11, 12, 6, 18, 21, 9, 5, 4, 10, 23, 1].map .lane)
  exitArgs := [.pass 3, .abOff 2384#64, .rcBase, .abOff 25040#64, .abOff 23504#64,
    .abOff 23768#64, .abOff 25504#64, .pass 0, .abOff 23515#64, .pass 1, .lane 0, .pass 2] ++
    ([8, 20, 3, 16, 24, 13, 2, 17, 14, 7, 19, 22, 11, 12, 6, 18, 21, 9, 5, 4, 10, 23, 1].map .lane)
  passSyms := fun ctx => [.val (.int .w64 544#64), .val (.int .w64 256#64), .val (.int .w64 ctx.1), .val (.int .w64 ctx.2)]

private def k7Meta : KgKeccakMeta (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) where
  bEntry := 95; bExit := 99
  wrSlots := [(2064, 16), (2160, 16), (2320, 16), (2176, 16), (2016, 16), (2336, 16), (2272, 16), (2080, 16), (2224, 16), (2000, 16), (2208, 16), (2240, 16), (2192, 16)]
  loopSpillIdx := [(2016, 2), (2064, 10), (2080, 1), (2160, 3), (2176, 5), (2320, 9), (2336, 4)]
  exitSpillIdx := [(2016, 2), (2064, 10), (2080, 1), (2160, 3), (2176, 5), (2320, 9), (2336, 4)]
  params := [.pass 3, .pass 4, .abOff 2384#64, .rcBase, .abOff 25040#64, .abOff 23504#64,
    .abOff 23768#64, .abOff 25504#64, .pass 5, .pass 0, .abOff 23515#64, .pass 1, .pass 2] ++
    ([14, 21, 17, 18, 7, 8, 16, 20, 23, 12, 22, 15, 19, 13, 11, 6, 0, 24].map .lane) ++ [.rcOff]
  exitArgs := [.pass 3, .pass 4, .abOff 2384#64, .rcBase, .abOff 25040#64, .abOff 23504#64,
    .abOff 23768#64, .abOff 25504#64, .pass 5, .pass 0, .abOff 23515#64, .pass 1, .pass 2] ++
    ([14, 21, 17, 18, 7, 8, 16, 20, 23, 12, 22, 15, 19, 13, 11, 6, 0, 24].map .lane)
  passSyms := fun ctx => [.val (.int .w64 544#64), .val (.int .w64 256#64), .val (.int .w64 ctx.1),
    .val (.int .w64 ctx.2.1), .val (.int .w64 ctx.2.2.1), .val (.int .w64 ctx.2.2.2)]

private theorem k0_check : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5KyberKg_l1 5 9 25440 k0Meta.toCfg = true := by rfl_kernel
private theorem k1_check : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5KyberKg_l1 10 14 25440 k1Meta.toCfg = true := by rfl_kernel
private theorem k2_check : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5KyberKg_l1 15 19 25440 k2Meta.toCfg = true := by rfl_kernel
private theorem k3_check : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5KyberKg_l1 20 24 25440 k3Meta.toCfg = true := by rfl_kernel
private theorem k4_check : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5KyberKg_l1 25 29 25440 k4Meta.toCfg = true := by rfl_kernel
private theorem k5_check : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5KyberKg_l1 30 34 25440 k5Meta.toCfg = true := by rfl_kernel
private theorem k6_check : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5KyberKg_l1 89 93 25440 k6Meta.toCfg = true := by rfl_kernel
private theorem k7_check : MlKemV5RejKeccak.checkKeccak24Flat mlkemV5KyberKg_l1 95 99 25440 k7Meta.toCfg = true := by rfl_kernel

private theorem k0_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64) (s0 s1 : KeccakState) (stack : List (BitVec 8)) :
    KgKeccakStmt k0Meta c envCtx cfg ab Stop rs s0 s1 stack :=
  bufReaches_kgKeccak_of_check k0Meta c k0_check (by decide) (by decide) (by decide) s0 s1 stack

private theorem k1_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64) (s0 s1 : KeccakState) (stack : List (BitVec 8)) :
    KgKeccakStmt k1Meta c envCtx cfg ab Stop rs s0 s1 stack :=
  bufReaches_kgKeccak_of_check k1Meta c k1_check (by decide) (by decide) (by decide) s0 s1 stack

private theorem k2_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64) (s0 s1 : KeccakState) (stack : List (BitVec 8)) :
    KgKeccakStmt k2Meta c envCtx cfg ab Stop rs s0 s1 stack :=
  bufReaches_kgKeccak_of_check k2Meta c k2_check (by decide) (by decide) (by decide) s0 s1 stack

private theorem k3_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64) (s0 s1 : KeccakState) (stack : List (BitVec 8)) :
    KgKeccakStmt k3Meta c envCtx cfg ab Stop rs s0 s1 stack :=
  bufReaches_kgKeccak_of_check k3Meta c k3_check (by decide) (by decide) (by decide) s0 s1 stack

private theorem k4_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64) (s0 s1 : KeccakState) (stack : List (BitVec 8)) :
    KgKeccakStmt k4Meta c envCtx cfg ab Stop rs s0 s1 stack :=
  bufReaches_kgKeccak_of_check k4Meta c k4_check (by decide) (by decide) (by decide) s0 s1 stack

private theorem k5_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64) (s0 s1 : KeccakState) (stack : List (BitVec 8)) :
    KgKeccakStmt k5Meta c envCtx cfg ab Stop rs s0 s1 stack :=
  bufReaches_kgKeccak_of_check k5Meta c k5_check (by decide) (by decide) (by decide) s0 s1 stack

private theorem k6_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c c1 : BitVec 64) (s0 s1 : KeccakState) (stack : List (BitVec 8)) :
    KgKeccakStmt k6Meta (c, c1) envCtx cfg ab Stop rs s0 s1 stack :=
  bufReaches_kgKeccak_of_check k6Meta (c, c1) k6_check (by decide) (by decide) (by decide) s0 s1 stack

private theorem k7_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c c1 wA wB : BitVec 64) (s0 s1 : KeccakState) (stack : List (BitVec 8)) :
    KgKeccakStmt k7Meta (c, c1, wA, wB) envCtx cfg ab Stop rs s0 s1 stack :=
  bufReaches_kgKeccak_of_check k7Meta (c, c1, wA, wB) k7_check (by decide) (by decide) (by decide) s0 s1 stack

/-! ### 4C. Glue Blocks (`b4`, `b9`, `b14`, `b19`, `b24`, `b29`) & Unified `Squeeze3` (`b34..b41 → b43`) -/

private def kgPrologueC16 (rho : List (BitVec 8)) : List (Nat × BitVec 128) :=
  [(64, kgCst7Vec), (80, kgCst8Vec), (96, kgCst6Vec), (112, kgCst5Vec), (192, kgCst3Vec),
   (208, rhoWord64 rho 3 ++ rhoWord64 rho 3), (224, rhoWord64 rho 2 ++ rhoWord64 rho 2),
   (240, rhoWord64 rho 1 ++ rhoWord64 rho 1), (256, rhoWord64 rho 0 ++ rhoWord64 rho 0)]

private theorem kgPrologueStack_spillsMatch {ab0 seedPtr outPtr : BitVec 64}
    {rho sigma : List (BitVec 8)} {stack : List (BitVec 8)}
    (hP : KgPrologueStack ab0 seedPtr outPtr rho sigma stack) :
    SpillsMatch stack (kgPrologueC16 rho) := by
  intro p hp; simp only [kgPrologueC16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by dsimp only; decide, hP.cst_64⟩
  · exact ⟨by dsimp only; decide, hP.cst_80⟩
  · exact ⟨by dsimp only; decide, hP.cst_96⟩
  · exact ⟨by dsimp only; decide, hP.cst_112⟩
  · exact ⟨by dsimp only; decide, hP.cst_192⟩
  · exact ⟨by dsimp only; decide, hP.rhoDup_208⟩
  · exact ⟨by dsimp only; decide, hP.rhoDup_224⟩
  · exact ⟨by dsimp only; decide, hP.rhoDup_240⟩
  · exact ⟨by dsimp only; decide, hP.rhoDup_256⟩

private theorem subSlice_of_eq {st st' : List (BitVec 8)} {lo n a k : Nat}
    (h1 : lo ≤ a) (h2 : a + k ≤ lo + n)
    (hEq : (st'.drop lo).take n = (st.drop lo).take n) :
    (st'.drop a).take k = (st.drop a).take k := by
  have hSub := congrArg (fun l => (l.drop (a - lo)).take k) hEq
  rw [MlKemV5SymEngine.slice_of_slice (by omega), MlKemV5SymEngine.slice_of_slice (by omega),
      show lo + (a - lo) = a by omega] at hSub
  exact hSub

private theorem kgPrologueStack_preserved {ab0 seedPtr outPtr : BitVec 64}
    {rho sigma : List (BitVec 8)} {stack stack' : List (BitVec 8)}
    (hLen' : stack'.length = 25440)
    (hLow : (stack'.drop 0).take 160 = (stack.drop 0).take 160)
    (hMid : (stack'.drop 192).take 80 = (stack.drop 192).take 80)
    (hSig : (stack'.drop 20944).take 64 = (stack.drop 20944).take 64)
    (hP : KgPrologueStack ab0 seedPtr outPtr rho sigma stack) :
    KgPrologueStack ab0 seedPtr outPtr rho sigma stack' :=
  { len_eq := hLen'
    rho_hi := by simpa using (subSlice_of_eq (a := 0) (k := 16) (by omega) (by omega) hLow).trans (by simpa using hP.rho_hi)
    rho_lo := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.rho_lo
    hdr_rhoPtr := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.hdr_rhoPtr
    hdr_seedPtr := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.hdr_seedPtr
    hdr_outPtr := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.hdr_outPtr
    hdr_tHatPtr := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.hdr_tHatPtr
    cst_64 := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.cst_64
    cst_80 := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.cst_80
    cst_96 := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.cst_96
    cst_112 := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.cst_112
    ptr_136 := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.ptr_136
    ptr_144 := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.ptr_144
    ptr_152 := (subSlice_of_eq (by omega) (by omega) hLow).trans hP.ptr_152
    cst_192 := (subSlice_of_eq (by omega) (by omega) hMid).trans hP.cst_192
    rhoDup_208 := (subSlice_of_eq (by omega) (by omega) hMid).trans hP.rhoDup_208
    rhoDup_224 := (subSlice_of_eq (by omega) (by omega) hMid).trans hP.rhoDup_224
    rhoDup_240 := (subSlice_of_eq (by omega) (by omega) hMid).trans hP.rhoDup_240
    rhoDup_256 := (subSlice_of_eq (by omega) (by omega) hMid).trans hP.rhoDup_256
    zero_20944 := (subSlice_of_eq (by omega) (by omega) hSig).trans hP.zero_20944
    sigma_20976 := (subSlice_of_eq (by omega) (by omega) hSig).trans hP.sigma_20976 }

private def k0SavedIdx : List (Nat × Nat) :=
  [(720, 0), (736, 18), (752, 8), (768, 20), (896, 10), (912, 5), (928, 15), (944, 16),
   (960, 11), (976, 17), (992, 2), (1008, 12), (1024, 7), (1184, 21), (1472, 1), (1488, 6),
   (1504, 3), (1520, 9), (1616, 13), (1632, 19), (1648, 14), (1984, 23), (2000, 4), (2144, 22), (2304, 24)]

private def k1SavedIdx : List (Nat × Nat) :=
  [(624, 0), (640, 20), (656, 2), (672, 7), (688, 3), (704, 9), (784, 10), (800, 15),
   (816, 11), (832, 17), (848, 12), (864, 18), (880, 13), (1168, 21), (1296, 5), (1312, 6),
   (1440, 1), (1456, 8), (1568, 16), (1584, 19), (1600, 14), (1664, 22), (1840, 4), (1952, 23), (2272, 24)]

private def k2SavedIdx : List (Nat × Nat) :=
  [(176, 20), (432, 0), (448, 10), (464, 5), (480, 15), (496, 16), (512, 6), (528, 11),
   (544, 12), (560, 7), (576, 18), (592, 13), (608, 14), (1216, 1), (1232, 2), (1248, 3),
   (1264, 8), (1280, 9), (1408, 17), (1424, 19), (1552, 4)]

private def k3SavedIdx : List (Nat × Nat) :=
  [(1056, 20), (1072, 0), (1088, 16), (1120, 10), (1136, 11), (1152, 8), (1184, 21),
   (1680, 5), (1744, 17), (1760, 6), (1776, 12), (1792, 18), (1808, 14), (1984, 23),
   (2032, 15), (2048, 1), (2096, 19), (2112, 7), (2128, 13), (2144, 22), (2256, 9),
   (2288, 3), (2304, 24), (2352, 2), (2368, 4)]

private def k4SavedIdx : List (Nat × Nat) :=
  [(160, 20), (272, 0), (288, 10), (304, 5), (320, 15), (336, 16), (352, 6), (368, 11),
   (384, 2), (400, 7), (416, 13), (1200, 1), (1328, 17), (1344, 12), (1360, 18), (1376, 19),
   (1392, 14), (1536, 3), (1824, 8), (1920, 9), (1936, 4)]

private def k5SavedIdx : List (Nat × Nat) :=
  [(1040, 20), (1104, 0), (1168, 21), (1664, 22), (1696, 17), (1712, 12), (1728, 18), (1856, 15),
   (1872, 16), (1888, 7), (1904, 8), (1936, 11), (1952, 23), (2016, 2), (2064, 10), (2080, 1),
   (2160, 3), (2176, 5), (2192, 13), (2208, 19), (2224, 6), (2240, 14), (2272, 24), (2320, 9), (2336, 4)]

private def mkLaneSpillsFn (idx : List (Nat × Nat)) (L : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  idx.map fun p => (p.1, L p.2)

private def mkLaneSpills (idx : List (Nat × Nat)) (s0 s1 : KeccakState) : List (Nat × BitVec 128) :=
  mkLaneSpillsFn idx (fun k => KeccakNeonDefs.dualLane s0 s1 k)

private theorem dualLane_shake128Init_rho (rho : List (BitVec 8)) (c8 r0 r1 : BitVec 8)
    {k : Nat} (hk : k < 4) :
    (rhoWord64 rho k ++ rhoWord64 rho k) =
      KeccakNeonDefs.dualLane (SampleNttLoopDefs.shake128InitState rho c8 r0)
        (SampleNttLoopDefs.shake128InitState rho c8 r1) k := by
  apply SampleNttLoopKeccakBase.ext_lane64_all; intro i; rw [KeccakNeonDefs.lane64_dualLane]
  fin_cases i <;>
    simp [SampleNttLoopDefs.shake128InitState_getD _ _ _ (by omega : k < 25),
      hk, rhoWord64, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64] <;>
    bv_solve

private theorem dualLane_shake128Init_zero (rho : List (BitVec 8)) (c8 r0 r1 : BitVec 8)
    {k : Nat} (hk : k < 25) (hGe : 5 ≤ k) (hNe20 : k ≠ 20) :
    (0#128 : BitVec 128) =
      KeccakNeonDefs.dualLane (SampleNttLoopDefs.shake128InitState rho c8 r0)
        (SampleNttLoopDefs.shake128InitState rho c8 r1) k := by
  apply SampleNttLoopKeccakBase.ext_lane64_all; intro i; rw [KeccakNeonDefs.lane64_dualLane]
  fin_cases i <;>
    (simp [SampleNttLoopDefs.shake128InitState_getD _ _ _ hk, show ¬ k < 4 by omega, show k ≠ 4 by omega, hNe20]; decide)

private theorem dualLane_shake128Init_pad20 (rho : List (BitVec 8)) (c8 r0 r1 : BitVec 8) :
    Ntt768SimdBase.simdFneg2d 0#128 =
      KeccakNeonDefs.dualLane (SampleNttLoopDefs.shake128InitState rho c8 r0)
        (SampleNttLoopDefs.shake128InitState rho c8 r1) 20 := by
  apply SampleNttLoopKeccakBase.ext_lane64_all; intro i; rw [KeccakNeonDefs.lane64_dualLane]
  fin_cases i <;>
    simp [SampleNttLoopDefs.shake128InitState_getD _ _ _ (by decide : 20 < 25),
      Ntt768SimdBase.simdFneg2d, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64] <;>
    decide

private def initLaneVal (rho : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  if k < 4 then rhoWord64 rho k ++ rhoWord64 rho k
  else if k = 20 then Ntt768SimdBase.simdFneg2d 0#128
  else 0#128

private theorem dualLane_shake128Init_simp (rho : List (BitVec 8)) (c8 r0 r1 : BitVec 8)
    (k : Nat) (hk : k < 25) (hNe4 : k ≠ 4) :
    KeccakNeonDefs.dualLane (SampleNttLoopDefs.shake128InitState rho c8 r0)
      (SampleNttLoopDefs.shake128InitState rho c8 r1) k = initLaneVal rho k := by
  unfold initLaneVal
  split_ifs with h1 h2
  · exact (dualLane_shake128Init_rho rho c8 r0 r1 h1).symm
  · subst h2; exact (dualLane_shake128Init_pad20 rho c8 r0 r1).symm
  · exact (dualLane_shake128Init_zero rho c8 r0 r1 hk (by omega) h2).symm

private theorem map_kParam_shake128Init (passSyms : List ExtVal) (rho : List (BitVec 8)) (c8 r0 r1 : BitVec 8) :
    ∀ ps : List KeccakNeonPermute.KParamDesc,
      ps.all (fun p => match p with | .lane k => decide (k < 25 ∧ k ≠ 4) | _ => true) = true →
      ps.map (kParamToExtVal passSyms (fun k => KeccakNeonDefs.dualLane
        (SampleNttLoopDefs.shake128InitState rho c8 r0)
        (SampleNttLoopDefs.shake128InitState rho c8 r1) k)) =
      ps.map (kParamToExtVal passSyms (initLaneVal rho))
  | [], _ => rfl
  | p :: ps, hAll => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      simp only [List.map_cons, map_kParam_shake128Init passSyms rho c8 r0 r1 ps hAll.2]
      cases p with
      | lane k =>
          simp only [decide_eq_true_eq] at hAll
          simp only [kParamToExtVal, initLaneVal, dualLane_shake128Init_simp rho c8 r0 r1 k hAll.1.1 hAll.1.2]
      | rcBase | rcOff | abOff _ | pass _ => rfl

private def b4Lane4Raw (c3 c5 : BitVec 128) (c : BitVec 64) : BitVec 128 :=
  let v2352 := Ntt768SimdBase.simdIns8 0#128 0 (c.truncate 8)
  let c128 : BitVec 128 := 160963658725094870944756432904323103#128
  bvInsertBits 64 64 (((v2352 ^^^ c128) &&& c3) ^^^ c128) (((v2352 ^^^ c5) &&& c3) ^^^ c5)

private def b4Lane4 (c : BitVec 64) : BitVec 128 := b4Lane4Raw kgCst3Vec kgCst5Vec c

private theorem kgSimdIns8_zero_0 (b : BitVec 8) : Ntt768SimdBase.simdIns8 0#128 0 b = b.zeroExtend 128 := by
  have hL : ∀ i : Fin 16,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 (Ntt768SimdBase.simdIns8 0#128 0 b) i =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 (b.zeroExtend 128) i := by
    intro i
    simp only [Ntt768SimdBase.simdIns8, MlKemV5SymEngine.lane8_pack16x8]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hi : i.val = 0
    · simp [hi, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8, hk]; omega
    · simp [hi, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8, hk]
      intro _; exact BitVec.getLsbD_of_ge b (8 * i.val + k) (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 := congrArg (fun x => x.getLsbD (k % 8)) (hL ⟨k / 8, by omega⟩)
  simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8, BitVec.getLsbD_extractLsb',
    show k % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (k / 8) + k % 8 = k by omega] at h1
  exact h1

private theorem b4Lane4_byte_ok (b : BitVec 8) :
    let v2352 := Ntt768SimdBase.simdIns8 0#128 0 b
    let c128 : BitVec 128 := 160963658725094870944756432904323103#128
    let c3 : BitVec 128 := 0xffffffffffffffffffffffffff0000ff#128
    let c5 : BitVec 128 := 0x000000000000000000000000001f0100#128
    let v := bvInsertBits 64 64 (((v2352 ^^^ c128) &&& c3) ^^^ c128) (((v2352 ^^^ c5) &&& c3) ^^^ c5)
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0 =
      (b.zeroExtend 64 ||| (0#8 : BitVec 8).zeroExtend 64 <<< 8 ||| 0x00000000001f0000#64) ∧
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1 =
      (b.zeroExtend 64 ||| (1#8 : BitVec 8).zeroExtend 64 <<< 8 ||| 0x00000000001f0000#64) := by
  dsimp only; rw [kgSimdIns8_zero_0]
  constructor <;> (simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, bvInsertBits]; bv_solve)

private theorem b4Lane4_eq_dualLane (rho : List (BitVec 8)) (c : BitVec 64) :
    b4Lane4 c = KeccakNeonDefs.dualLane (SampleNttLoopDefs.shake128InitState rho (c.truncate 8) 0#8)
      (SampleNttLoopDefs.shake128InitState rho (c.truncate 8) 1#8) 4 := by
  have hC3 : kgCst3Vec = 0xffffffffffffffffffffffffff0000ff#128 := by decide
  have hC5 : kgCst5Vec = 0x000000000000000000000000001f0100#128 := by decide
  have ⟨h0, h1⟩ := b4Lane4_byte_ok (c.truncate 8)
  apply SampleNttLoopKeccakBase.ext_lane64_all; intro i; rw [KeccakNeonDefs.lane64_dualLane]
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Nat.one_ne_zero, ite_true, ite_false];
     rw [SampleNttLoopDefs.shake128InitState_getD _ _ _ (by decide : 4 < 25)];
     simp only [b4Lane4, b4Lane4Raw, hC3, hC5, (by decide : ¬ (4 : Nat) < 4), ite_false, ite_true];
     first | exact h0 | exact h1)

private def b9Lane4Raw (c3 c6 c8 : BitVec 128) (c : BitVec 64) : BitVec 128 :=
  let v2352 := Ntt768SimdBase.simdIns8 0#128 0 (c.truncate 8)
  bvInsertBits 64 64 (c6 ^^^ ((c6 ^^^ v2352) &&& c3)) (((v2352 ^^^ c8) &&& c3) ^^^ c8)

private def b9Lane5Raw (c3 c6 c8 : BitVec 128) (c : BitVec 64) : BitVec 128 :=
  let v2352 := Ntt768SimdBase.simdIns8 0#128 0 (c.truncate 8)
  Ntt768SimdBase.simdZip2_2d (c6 ^^^ ((c6 ^^^ v2352) &&& c3)) (((v2352 ^^^ c8) &&& c3) ^^^ c8)

private def b9Lane4 (c : BitVec 64) : BitVec 128 := b9Lane4Raw kgCst3Vec kgCst6Vec kgCst8Vec c
private def b9Lane5 (c : BitVec 64) : BitVec 128 := b9Lane5Raw kgCst3Vec kgCst6Vec kgCst8Vec c

private theorem b9Lane45_byte_ok (b : BitVec 8) :
    let v2352 := Ntt768SimdBase.simdIns8 0#128 0 b
    let c3 : BitVec 128 := 0xffffffffffffffffffffffffff0000ff#128
    let c6 : BitVec 128 := 0x000000000000000000000000001f0200#128
    let c8 : BitVec 128 := 0x000000000000000000000000001f0300#128
    let lo := c6 ^^^ ((c6 ^^^ v2352) &&& c3)
    let hi := ((v2352 ^^^ c8) &&& c3) ^^^ c8
    let v4 := bvInsertBits 64 64 lo hi
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v4 0 =
      (b.zeroExtend 64 ||| (2#8 : BitVec 8).zeroExtend 64 <<< 8 ||| 0x00000000001f0000#64) ∧
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v4 1 =
      (b.zeroExtend 64 ||| (3#8 : BitVec 8).zeroExtend 64 <<< 8 ||| 0x00000000001f0000#64) ∧
    Ntt768SimdBase.simdZip2_2d lo hi = 0#128 := by
  dsimp only; rw [kgSimdIns8_zero_0]
  refine ⟨?_, ?_, ?_⟩
  · simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, bvInsertBits]; bv_solve
  · simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, bvInsertBits]; bv_solve
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hL : ∀ i : Fin 2,
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
          (Ntt768SimdBase.simdZip2_2d
            (0x000000000000000000000000001f0200#128 ^^^ ((0x000000000000000000000000001f0200#128 ^^^ b.zeroExtend 128) &&& 0xffffffffffffffffffffffffff0000ff#128))
            (((b.zeroExtend 128 ^^^ 0x000000000000000000000000001f0300#128) &&& 0xffffffffffffffffffffffffff0000ff#128) ^^^ 0x000000000000000000000000001f0300#128)) i =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 0#128 i := by
      intro i; fin_cases i <;>
        (simp only [Ntt768SimdBase.simdZip2_2d, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64]; bv_solve)
    have h1 := congrArg (fun x => x.getLsbD (k % 64)) (hL ⟨k / 64, by omega⟩)
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64, BitVec.getLsbD_extractLsb',
      show k % 64 < 64 by omega, decide_true, Bool.true_and, show 64 * (k / 64) + k % 64 = k by omega] at h1
    exact h1

private theorem b9Lane4_eq_dualLane (rho : List (BitVec 8)) (c : BitVec 64) :
    b9Lane4 c = KeccakNeonDefs.dualLane (SampleNttLoopDefs.shake128InitState rho (c.truncate 8) 2#8)
      (SampleNttLoopDefs.shake128InitState rho (c.truncate 8) 3#8) 4 := by
  have hC3 : kgCst3Vec = 0xffffffffffffffffffffffffff0000ff#128 := by decide
  have hC6 : kgCst6Vec = 0x000000000000000000000000001f0200#128 := by decide
  have hC8 : kgCst8Vec = 0x000000000000000000000000001f0300#128 := by decide
  have ⟨h0, h1, _⟩ := b9Lane45_byte_ok (c.truncate 8)
  apply SampleNttLoopKeccakBase.ext_lane64_all; intro i; rw [KeccakNeonDefs.lane64_dualLane]
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Nat.one_ne_zero, ite_true, ite_false];
     rw [SampleNttLoopDefs.shake128InitState_getD _ _ _ (by decide : 4 < 25)];
     simp only [b9Lane4, b9Lane4Raw, hC3, hC6, hC8, (by decide : ¬ (4 : Nat) < 4), ite_false, ite_true];
     first | exact h0 | exact h1)

private theorem b9Lane5_eq_zero (c : BitVec 64) : b9Lane5 c = 0#128 := by
  have hC3 : kgCst3Vec = 0xffffffffffffffffffffffffff0000ff#128 := by decide
  have hC6 : kgCst6Vec = 0x000000000000000000000000001f0200#128 := by decide
  have hC8 : kgCst8Vec = 0x000000000000000000000000001f0300#128 := by decide
  simp only [b9Lane5, b9Lane5Raw, hC3, hC6, hC8]
  exact (b9Lane45_byte_ok (c.truncate 8)).2.2

/-! #### `b19`, `b24`, `b29` glue blocks via `bufReaches_kgPath` -/

private def b19WrSlots : List (Nat × Nat) :=
  [(432, 16), (560, 16), (1280, 16), (544, 16), (528, 16), (608, 16), (1408, 16), (512, 16),
   (496, 16), (480, 16), (464, 16), (448, 16), (1264, 16), (592, 16), (576, 16), (1424, 16), (176, 16)]

private def b24WrSlots : List (Nat × Nat) :=
  [(1536, 16), (2144, 16), (1776, 16), (2048, 16), (1072, 16), (1984, 16), (2304, 16), (2256, 16),
   (1152, 16), (2096, 16), (2128, 16), (2112, 16), (1792, 16), (1136, 16), (2032, 16), (1936, 16),
   (1184, 16), (1808, 16), (1744, 16), (1824, 16), (1088, 16), (1920, 16), (1120, 16), (1056, 16)]

private def b29WrSlots : List (Nat × Nat) :=
  [(272, 16), (384, 16), (2160, 16), (2176, 16), (2224, 16), (2192, 16), (1392, 16), (2336, 16),
   (1712, 16), (1344, 16), (416, 16), (400, 16), (368, 16), (352, 16), (1328, 16), (1360, 16),
   (1376, 16), (160, 16), (1888, 16), (1856, 16), (336, 16), (320, 16), (304, 16), (288, 16)]

private theorem b19_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (L : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none] 19 20 (k2Meta.exitSArgs c L) (k3Meta.loopSArgs c L) none
      (k2Meta.exitSpills L) [] b19WrSlots
      (mkLaneSpillsFn (k2SavedIdx.filter fun p => p.1 != 1216 && p.1 != 1232 && p.1 != 1248) L) [] [] stack := ⟨by rfl_kernel⟩

private theorem b19_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64)
    (hAlign : (ab 0).toNat % 16 = 0) (s0 s1 : KeccakState) {stack : List (BitVec 8)}
    (hLen : stack.length = 25440)
    (hSp : SpillsMatch stack (k2Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s0 s1 k)))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b19WrSlots lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (mkLaneSpills (k2SavedIdx.filter fun p => p.1 != 1216 && p.1 != 1232 && p.1 != 1248) s0 s1) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 20
        ((k3Meta.loopSArgs c (fun k => KeccakNeonDefs.dualLane s0 s1 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 19
      ((k2Meta.exitSArgs c (fun k => KeccakNeonDefs.dualLane s0 s1 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem :=
  bufReaches_kgPath hAlign hLen (b19_path_ok (ab 0) envCtx c _ stack) (fun _ _ h => nomatch h) hSp
    (cache8Match_nil _ _) (fun _ h => nomatch h) fun st' hL' hP' hOut _ => hCont st' hL' hP' hOut

private theorem b24_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (L3 L1 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none] 24 25 (k3Meta.exitSArgs c L3) (k4Meta.loopSArgs c L1) none
      (k3Meta.exitSpills L3 ++ mkLaneSpillsFn k1SavedIdx L1) [] b24WrSlots
      (mkLaneSpillsFn k3SavedIdx L3 ++ k4Meta.loopSpills L1) [] [] stack := ⟨by rfl_kernel⟩

private theorem b24_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64)
    (hAlign : (ab 0).toNat % 16 = 0) (s0_3 s1_3 s2_1 s3_1 : KeccakState) {stack : List (BitVec 8)}
    (hLen : stack.length = 25440)
    (hSpK3 : SpillsMatch stack (k3Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s0_3 s1_3 k)))
    (hSpK1 : SpillsMatch stack (mkLaneSpills k1SavedIdx s2_1 s3_1))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b24WrSlots lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (mkLaneSpills k3SavedIdx s0_3 s1_3) →
      SpillsMatch stack' (k4Meta.loopSpills (fun k => KeccakNeonDefs.dualLane s2_1 s3_1 k)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 25
        ((k4Meta.loopSArgs c (fun k => KeccakNeonDefs.dualLane s2_1 s3_1 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 24
      ((k3Meta.exitSArgs c (fun k => KeccakNeonDefs.dualLane s0_3 s1_3 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem :=
  bufReaches_kgPath hAlign hLen (b24_path_ok (ab 0) envCtx c _ _ stack) (fun _ _ h => nomatch h)
    (spillsMatch_append hSpK3 hSpK1) (cache8Match_nil _ _) (fun _ h => nomatch h) fun st' hL' hP' hOut _ =>
    let ⟨h3, h4⟩ := spillsMatch_append_elim hOut
    hCont st' hL' hP' h3 h4

private theorem b29_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (L4 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none] 29 30 (k4Meta.exitSArgs c L4) (k5Meta.loopSArgs c L4) none
      (k4Meta.exitSpills L4) [] b29WrSlots
      (mkLaneSpillsFn (k4SavedIdx.filter fun p => p.1 != 1200) L4 ++ k5Meta.loopSpills L4) [] [] stack := ⟨by rfl_kernel⟩

private theorem b29_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64)
    (hAlign : (ab 0).toNat % 16 = 0) (s2_2 s3_2 : KeccakState) {stack : List (BitVec 8)}
    (hLen : stack.length = 25440)
    (hSp : SpillsMatch stack (k4Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s2_2 s3_2 k)))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b29WrSlots lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (mkLaneSpills (k4SavedIdx.filter fun p => p.1 != 1200) s2_2 s3_2) →
      SpillsMatch stack' (k5Meta.loopSpills (fun k => KeccakNeonDefs.dualLane s2_2 s3_2 k)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 30
        ((k5Meta.loopSArgs c (fun k => KeccakNeonDefs.dualLane s2_2 s3_2 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 29
      ((k4Meta.exitSArgs c (fun k => KeccakNeonDefs.dualLane s2_2 s3_2 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem :=
  bufReaches_kgPath hAlign hLen (b29_path_ok (ab 0) envCtx c _ stack) (fun _ _ h => nomatch h) hSp
    (cache8Match_nil _ _) (fun _ h => nomatch h) fun st' hL' hP' hOut _ =>
    let ⟨h4, h5⟩ := spillsMatch_append_elim hOut
    hCont st' hL' hP' h4 h5

/-! #### `b4`, `b9`, and `b14` proofs -/

private def b4EntrySArgs (c : BitVec 64) : List ExtVal :=
  [ .val (.int .w64 c), .ptr 0 2384, .ptr 2 0, .ptr 0 21072, .ptr 0 25040, .ptr 0 23504,
    .ptr 0 23768, .ptr 0 25504, .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64) ]

private def kgPrologueC16Raw (c7 c8 c6 c5 c3 r3 r2 r1 r0 : BitVec 128) : List (Nat × BitVec 128) :=
  [(64, c7), (80, c8), (96, c6), (112, c5), (192, c3), (208, r3), (224, r2), (240, r1), (256, r0)]

private def b4PostSArgsRaw (c : BitVec 64) (r0 r1 r2 r3 : BitVec 128) : List ExtVal :=
  [ .val (.int .w64 0#64), .ptr 0 2384, .ptr 2 0, .ptr 0 21072, .ptr 0 25040, .ptr 0 23504,
    .ptr 0 23768, .ptr 0 25504, .val (.v128 r0), .val (.int .w64 544#64), .ptr 0 23515,
    .val (.int .w64 256#64), .val (.int .w64 c), .val (.v128 0#128), .val (.v128 r2), .val (.v128 r3),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
    .val (.v128 r1), .val (.v128 (Ntt768SimdBase.simdFneg2d 0#128)),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
    .val (.v128 0#128), .val (.v128 0#128) ]

private def b4PreWrSlots : List (Nat × Nat) := [(25040, 16), (25056, 16)]
private def b4PostWrSlots : List (Nat × Nat) := [(2000, 16), (2352, 16)]

private theorem b4_pre_step_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64) (stack : List (BitVec 8)) :
    match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk 4).ops.take 14) (b4EntrySArgs c).reverse
        (mkKgExtBuf ab0 none [] [] stack :: kgRoExtBufs envCtx) with
    | some (senv', eb0' :: roTail) =>
        ([8, 4, 2].map (extEnvGet senv'), roTail, eb0'.base, eb0'.len, eb0'.dq, eb0'.constBytes, eb0'.clobbered,
         lookupSlot 25040 .w128 eb0'.slots, lookupSlot 25056 .w128 eb0'.slots) =
        ([.ptr 0 2384, .val (.int .w64 0#64), .val (.int .w64 2176#64)], kgRoExtBufs envCtx,
         ab0, 25440, .full, some stack, b4PreWrSlots, some (.val (.v128 0#128)), some (.val (.v128 0#128)))
    | _ => False := by rfl

private theorem b4_post_step_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (retVal : Val) (c7 c8 c6 c5 c3 r3 r2 r1 r0 : BitVec 128) (stack0 stack1 : List (BitVec 8)) :
    match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk 4).ops.take 14) (b4EntrySArgs c).reverse
        (mkKgExtBuf ab0 none [] [] stack0 :: kgRoExtBufs envCtx) with
    | some (senv1, _) =>
        match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk 4).ops.drop 15) (.val retVal :: senv1)
            (mkKgExtBuf ab0 none (kgPrologueC16Raw c7 c8 c6 c5 c3 r3 r2 r1 r0) [] stack1 :: kgRoExtBufs envCtx) with
        | some (senv2, eb0' :: roTail) =>
            ([38, 69, 68, 67, 66, 65, 64, 63, 4, 62, 61, 60, 57, 34, 29, 32, 11, 10, 18, 21,
              20, 17, 36, 41, 42, 2, 22, 3, 7, 27, 25, 19, 35, 12, 24, 23].map (extEnvGet senv2),
             roTail, eb0'.base, eb0'.len, eb0'.dq, eb0'.constBytes, eb0'.clobbered,
             lookupSlot 2000 .w128 eb0'.slots, lookupSlot 2352 .w128 eb0'.slots) =
            (b4PostSArgsRaw c r0 r1 r2 r3, kgRoExtBufs envCtx,
             ab0, 25440, .full, some stack1, b4PostWrSlots,
             some (.val (.v128 (b4Lane4Raw c3 c5 c))),
             some (.val (.v128 (Ntt768SimdBase.simdIns8 0#128 0 (c.truncate 8)))))
        | _ => False
    | _ => False := by rfl

private theorem b4_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {seedPtr outPtr : BitVec 64} {rho sigma : List (BitVec 8)} {stack : List (BitVec 8)} (c : Nat)
    (hAlign : (ab 0).toNat % 16 = 0) (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hMemset : KyberKgSampleMemsetOk envCtx) (hP : KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack)
    (hCont : ∀ stack', KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack' →
      (stack'.drop 2384).take 2176 = List.replicate 2176 0#8 →
      (stack'.drop 25040).take 32 = List.replicate 32 0#8 →
      (stack'.drop 10704).take 8192 = (stack.drop 10704).take 8192 →
      SpillsMatch stack' (k0Meta.loopSpills (fun k => KeccakNeonDefs.dualLane
        (SampleNttLoopDefs.shake128InitState rho ((BitVec.ofNat 64 c).truncate 8) 0#8)
        (SampleNttLoopDefs.shake128InitState rho ((BitVec.ofNat 64 c).truncate 8) 1#8) k)) →
      SpillsMatch stack' [(2352, Ntt768SimdBase.simdIns8 0#128 0 ((BitVec.ofNat 64 c).truncate 8))] →
      (ptsTo (ab 0) .full stack' ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440) post tailPost 5
          ((k0Meta.loopSArgs (BitVec.ofNat 64 c) (fun k => KeccakNeonDefs.dualLane
            (SampleNttLoopDefs.shake128InitState rho ((BitVec.ofNat 64 c).truncate 8) 0#8)
            (SampleNttLoopDefs.shake128InitState rho ((BitVec.ofNat 64 c).truncate 8) 1#8) k)).map
            (ExtVal.eval (kgBasesFn (ab 0) envCtx))) []) :
    (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 4 (b4EntryArgs (ab 0) envCtx c) [] := by
  set c64 : BitVec 64 := BitVec.ofNat 64 c
  let bases := kgBasesFn (ab 0) envCtx
  rw [show b4EntryArgs (ab 0) envCtx c = (b4EntrySArgs c64).map (ExtVal.eval bases) by
    simp [b4EntryArgs, b4EntrySArgs, ExtVal.eval, bases, kgBasesFn, c64]]
  refine arm64WpPromotedBlock_of_wpBlockTerm_kept25440 ?_
  refine wpBlockTerm_enter_arm64 (kgBlk_getElem? 4 rfl) ?_
  rw [← List.map_reverse, show (kgBlk 4).ops = ((kgBlk 4).ops.take 14) ++ (Op.call 0 1 [8, 4, 2] :: (kgBlk 4).ops.drop 15) from rfl]
  have hPre := b4_pre_step_ok (ab 0) envCtx c64 stack
  cases hSt1 : stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk 4).ops.take 14) (b4EntrySArgs c64).reverse
      (mkKgExtBuf (ab 0) none [] [] stack :: kgRoExtBufs envCtx) with
  | none => simp [hSt1] at hPre
  | some p1 =>
    rcases p1 with ⟨senv1, b1s⟩; cases b1s with
    | nil => simp [hSt1] at hPre
    | cons eb1 ro1 =>
      simp only [hSt1, Prod.mk.injEq] at hPre
      rcases hPre with ⟨hCallA1, rfl, hB1, hL1, hD1, hCb1, hWr1, hZ0, hZ1⟩
      refine wpOps_kgExt_seg hAlign hP.len_eq (spillsMatch_nil _) (cache8Match_nil _ _)
        (MlKemV5SymEngine.extEnvMatches_map_eval rfl) hSt1 hB1 hL1 hD1 hCb1 fun env1 stack1 hEnv1 hLen1 hPres1 hM1 => ?_
      rw [hWr1] at hPres1
      have hCallEv : envGetList env1 [8, 4, 2] =
          [.int .w64 (ab 0 + BitVec.ofNat 64 2384), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 2176)] := by
        have hM := MlKemV5SymEngine.extEnvGetList_matches hEnv1 [8, 4, 2]
        rw [hCallA1] at hM; rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hM]; rfl
      refine wpOps_call_memset_full hBase hMemset hLen1 (by omega) (by omega) hCallEv fun retVal => ?_
      set stack2 := updateBytes stack1 2384 (List.replicate 2176 0#8)
      have hEnd2 : 2384 + (List.replicate 2176 0#8).length ≤ stack1.length := by rw [List.length_replicate, hLen1]; omega
      have hLen2 : stack2.length = 25440 := by rw [MlKemV5SymEngine.updateBytes_length hEnd2, hLen1]
      have hPres12 : ∀ lo n, kgDisjointRange lo n 2384 2176 = true → (stack2.drop lo).take n = (stack1.drop lo).take n := by
        intro lo n hD; simp only [kgDisjointRange, MlKemV5SymEngine.disjointRange_iff] at hD
        exact MlKemV5SymEngine.updateBytes_slice_disjoint (off' := lo) (len' := n) hEnd2 (by rw [List.length_replicate]; omega)
      have hP2 : KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack2 :=
        kgPrologueStack_preserved hLen2
          ((hPres12 0 160 (by decide)).trans (hPres1 0 160 (by decide)))
          ((hPres12 192 80 (by decide)).trans (hPres1 192 80 (by decide)))
          ((hPres12 20944 64 (by decide)).trans (hPres1 20944 64 (by decide))) hP
      have hPost := b4_post_step_ok (ab 0) envCtx c64 retVal kgCst7Vec kgCst8Vec kgCst6Vec kgCst5Vec kgCst3Vec
        (rhoWord64 rho 3 ++ rhoWord64 rho 3) (rhoWord64 rho 2 ++ rhoWord64 rho 2)
        (rhoWord64 rho 1 ++ rhoWord64 rho 1) (rhoWord64 rho 0 ++ rhoWord64 rho 0) stack stack2
      have hC16Eq : kgPrologueC16Raw kgCst7Vec kgCst8Vec kgCst6Vec kgCst5Vec kgCst3Vec
          (rhoWord64 rho 3 ++ rhoWord64 rho 3) (rhoWord64 rho 2 ++ rhoWord64 rho 2)
          (rhoWord64 rho 1 ++ rhoWord64 rho 1) (rhoWord64 rho 0 ++ rhoWord64 rho 0) = kgPrologueC16 rho := rfl
      rw [hSt1, hC16Eq] at hPost; dsimp only at hPost
      cases hSt2 : stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk 4).ops.drop 15) (.val retVal :: senv1)
          (mkKgExtBuf (ab 0) none (kgPrologueC16 rho) [] stack2 :: kgRoExtBufs envCtx) with
      | none => rw [hSt2] at hPost; exact hPost.elim
      | some p2 =>
        rcases p2 with ⟨senv2, b2s⟩; cases b2s with
        | nil => rw [hSt2] at hPost; exact hPost.elim
        | cons eb2 ro2 =>
          rw [hSt2] at hPost; dsimp only at hPost; simp only [Prod.mk.injEq] at hPost
          rcases hPost with ⟨hBrA2, rfl, hB2, hL2, hD2, hCb2, hWr2, hLk2000, hLk2352⟩
          rw [show (kgBlk 4).ops.drop 15 = (kgBlk 4).ops.drop 15 ++ [] from (List.append_nil _).symm]
          refine wpOps_kgExt_seg hAlign hLen2 (kgPrologueStack_spillsMatch hP2) (cache8Match_nil _ _)
            (List.Forall₂.cons (a := .val retVal) (b := retVal) (by rfl : ExtVal.Matches bases (.val retVal) retVal) hEnv1)
            hSt2 hB2 hL2 hD2 hCb2 fun env2 stack3 hEnv2 hLen3 hPres3 hM2 => ?_
          rw [hWr2] at hPres3
          have hTerm4 : (kgBlk 4).term = .br 5 [38, 69, 68, 67, 66, 65, 64, 63, 4, 62, 61, 60, 57,
              34, 29, 32, 11, 10, 18, 21, 20, 17, 36, 41, 42, 2, 22, 3, 7, 27, 25, 19, 35, 12, 24, 23] := rfl
          simp only [wpOps, hTerm4, wpTerm]
          have hBrEv : envGetList env2 [38, 69, 68, 67, 66, 65, 64, 63, 4, 62, 61, 60, 57,
              34, 29, 32, 11, 10, 18, 21, 20, 17, 36, 41, 42, 2, 22, 3, 7, 27, 25, 19, 35, 12, 24, 23] =
              (k0Meta.loopSArgs c64 (fun k => KeccakNeonDefs.dualLane
                (SampleNttLoopDefs.shake128InitState rho (c64.truncate 8) 0#8)
                (SampleNttLoopDefs.shake128InitState rho (c64.truncate 8) 1#8) k)).map (ExtVal.eval bases) := by
            have hM := MlKemV5SymEngine.extEnvGetList_matches hEnv2 [38, 69, 68, 67, 66, 65, 64, 63, 4, 62, 61, 60, 57,
              34, 29, 32, 11, 10, 18, 21, 20, 17, 36, 41, 42, 2, 22, 3, 7, 27, 25, 19, 35, 12, 24, 23]
            rw [hBrA2] at hM; rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hM]
            apply congrArg (List.map (ExtVal.eval bases))
            dsimp only [KgKeccakMeta.loopSArgs]
            rw [map_kParam_shake128Init _ rho (c64.truncate 8) 0#8 1#8 k0Meta.params rfl]
            rfl
          rw [hBrEv]
          refine wpBlockTerm_of_arm64WpPromotedBlock_kept25440 hBase ?_
          have hZ25040' : (stack3.drop 25040).take 32 = List.replicate 32 0#8 := by
            rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add, List.drop_drop,
                hPres3 25040 16 (by decide), hPres12 25040 16 (by decide), (hM1.get_slot128 hZ0).2,
                hPres3 25056 16 (by decide), hPres12 25056 16 (by decide), (hM1.get_slot128 hZ1).2]
            decide
          exact hCont stack3
            (kgPrologueStack_preserved hLen3 (hPres3 0 160 (by decide)) (hPres3 192 80 (by decide)) (hPres3 20944 64 (by decide)) hP2)
            (by rw [hPres3 2384 2176 (by decide)]; have hSl := MlKemV5SymEngine.updateBytes_slice_eq hEnd2; rw [List.length_replicate] at hSl; exact hSl)
            hZ25040'
            ((hPres3 10704 8192 (by decide)).trans ((hPres12 10704 8192 (by decide)).trans (hPres1 10704 8192 (by decide))))
            (fun p hp => by
              simp only [k0Meta, KgKeccakMeta.loopSpills, List.map_cons, List.map_nil, List.mem_singleton] at hp; subst hp
              rw [← b4Lane4_eq_dualLane rho c64]; exact ⟨by dsimp only; decide, (hM2.get_slot128 hLk2000).2⟩)
            (fun p hp => by
              simp only [List.mem_singleton] at hp; subst hp; exact ⟨by dsimp only; decide, (hM2.get_slot128 hLk2352).2⟩)

private def b9WrSlots : List (Nat × Nat) :=
  [(1840, 16), (1184, 16), (1632, 16), (1984, 16), (2304, 16), (2144, 16), (1520, 16), (1616, 16),
   (1024, 16), (1008, 16), (992, 16), (976, 16), (960, 16), (944, 16), (928, 16), (912, 16),
   (896, 16), (768, 16), (752, 16), (1648, 16), (736, 16), (720, 16)]

private def b9OutSArgsRaw (c : BitVec 64) (c3 c6 c8 r0 r1 r2 r3 : BitVec 128) : List ExtVal :=
  [ .val (.int .w64 0#64), .ptr 0 2384, .ptr 2 0, .ptr 0 21072, .ptr 0 25040, .ptr 0 23504,
    .ptr 0 23768, .ptr 0 25504, .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64),
    .val (.int .w64 c), .val (.v128 r0), .val (.v128 r3),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 (Ntt768SimdBase.simdFneg2d 0#128)),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 (b9Lane5Raw c3 c6 c8 c)), .val (.v128 0#128),
    .val (.v128 r1), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 r2),
    .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128), .val (.v128 0#128) ]

private theorem b9_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (c7 c8 c6 c5 c3 r3 r2 r1 r0 : BitVec 128) (L0 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none] 9 10 (k0Meta.exitSArgs c L0) (b9OutSArgsRaw c c3 c6 c8 r0 r1 r2 r3) none
      ((2352, Ntt768SimdBase.simdIns8 0#128 0 (c.truncate 8)) :: kgPrologueC16Raw c7 c8 c6 c5 c3 r3 r2 r1 r0 ++ k0Meta.exitSpills L0)
      [] b9WrSlots ((1840, b9Lane4Raw c3 c6 c8 c) :: mkLaneSpillsFn k0SavedIdx L0) [] [] stack := ⟨by rfl_kernel⟩

private theorem b9_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64)
    {seedPtr outPtr : BitVec 64} {rho sigma : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0)
    (s0_1 s1_1 : KeccakState) {stack : List (BitVec 8)}
    (hP : KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack)
    (hSp2352 : SpillsMatch stack [(2352, Ntt768SimdBase.simdIns8 0#128 0 (c.truncate 8))])
    (hSpK0 : SpillsMatch stack (k0Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s0_1 s1_1 k)))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b9WrSlots lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (mkLaneSpills k0SavedIdx s0_1 s1_1) →
      SpillsMatch stack' (k1Meta.loopSpills (fun k => KeccakNeonDefs.dualLane
        (SampleNttLoopDefs.shake128InitState rho (c.truncate 8) 2#8)
        (SampleNttLoopDefs.shake128InitState rho (c.truncate 8) 3#8) k)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 10
        ((k1Meta.loopSArgs c (fun k => KeccakNeonDefs.dualLane
          (SampleNttLoopDefs.shake128InitState rho (c.truncate 8) 2#8)
          (SampleNttLoopDefs.shake128InitState rho (c.truncate 8) 3#8) k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 9
      ((k0Meta.exitSArgs c (fun k => KeccakNeonDefs.dualLane s0_1 s1_1 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  refine bufReaches_kgPath hAlign hP.len_eq
    (b9_path_ok (ab 0) envCtx c kgCst7Vec kgCst8Vec kgCst6Vec kgCst5Vec kgCst3Vec
      (rhoWord64 rho 3 ++ rhoWord64 rho 3) (rhoWord64 rho 2 ++ rhoWord64 rho 2)
      (rhoWord64 rho 1 ++ rhoWord64 rho 1) (rhoWord64 rho 0 ++ rhoWord64 rho 0) _ stack)
    (fun _ _ h => nomatch h) (spillsMatch_append (spillsMatch_append hSp2352 (kgPrologueStack_spillsMatch hP)) hSpK0)
    (cache8Match_nil _ _) (fun _ h => nomatch h) fun stack' hLen' hPres' hOut16 _ => ?_
  have hArgsEq : (b9OutSArgsRaw c kgCst3Vec kgCst6Vec kgCst8Vec
      (rhoWord64 rho 0 ++ rhoWord64 rho 0) (rhoWord64 rho 1 ++ rhoWord64 rho 1)
      (rhoWord64 rho 2 ++ rhoWord64 rho 2) (rhoWord64 rho 3 ++ rhoWord64 rho 3)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)) =
      (k1Meta.loopSArgs c (fun k => KeccakNeonDefs.dualLane
        (SampleNttLoopDefs.shake128InitState rho (c.truncate 8) 2#8)
        (SampleNttLoopDefs.shake128InitState rho (c.truncate 8) 3#8) k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)) := by
    apply congrArg (List.map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
    dsimp only [KgKeccakMeta.loopSArgs]
    rw [map_kParam_shake128Init _ rho (c.truncate 8) 2#8 3#8 k1Meta.params rfl]
    simp only [b9OutSArgsRaw, show b9Lane5Raw kgCst3Vec kgCst6Vec kgCst8Vec c = 0#128 from b9Lane5_eq_zero c]
    rfl
  rw [hArgsEq]
  refine hCont stack' hLen' hPres' (spillsMatch_of_subset (fun _ hp => List.mem_cons_of_mem _ hp) hOut16) fun p hp => ?_
  simp only [k1Meta, KgKeccakMeta.loopSpills, List.map_cons, List.map_nil, List.mem_singleton] at hp; subst hp
  rw [← b9Lane4_eq_dualLane rho c]; exact hOut16 _ List.mem_cons_self

private def b14PreWrSlots : List (Nat × Nat) :=
  [(1952, 16), (2272, 16), (1664, 16), (1168, 16), (1600, 16), (880, 16), (1456, 16), (1584, 16),
   (864, 16), (848, 16), (832, 16), (816, 16), (1568, 16), (800, 16), (784, 16), (704, 16),
   (688, 16), (672, 16), (656, 16), (640, 16), (624, 16)]

private def b14PostWrSlots : List (Nat × Nat) := [(1552, 16)]

set_option maxRecDepth 2048 in
private theorem b14_pre_step_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (L1 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk 14).ops.take 56) (k1Meta.exitSArgs c L1).reverse
        (mkKgExtBuf ab0 none (k1Meta.exitSpills L1) [] stack :: kgRoExtBufs envCtx) with
    | some (senv', eb0' :: roTail) =>
        ([33, 29, 27].map (extEnvGet senv'), roTail, eb0'.base, eb0'.len, eb0'.dq, eb0'.constBytes, eb0'.clobbered,
         (mkLaneSpillsFn k1SavedIdx L1).map (fun p => lookupSlot p.1 .w128 eb0'.slots)) =
        ([.ptr 0 22376, .val (.int .w64 0#64), .val (.int .w64 712#64)], kgRoExtBufs envCtx,
         ab0, 25440, .full, some stack, b14PreWrSlots,
         (mkLaneSpillsFn k1SavedIdx L1).map (fun p => some (.val (.v128 p.2))))
    | _ => False := by rfl

set_option maxRecDepth 2048 in
private theorem b14_post_step_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (retVal : Val) (L0 L1 : Nat → BitVec 128) (stack0 stack1 : List (BitVec 8)) :
    match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk 14).ops.take 56) (k1Meta.exitSArgs c L1).reverse
        (mkKgExtBuf ab0 none (k1Meta.exitSpills L1) [] stack0 :: kgRoExtBufs envCtx) with
    | some (senv1, _) =>
        match stepKgExtOps kgExtCfgAny kgSymMap kgAllocaMap ((kgBlk 14).ops.drop 57) (.val retVal :: senv1)
            (mkKgExtBuf ab0 none (mkLaneSpillsFn k0SavedIdx L0) [] stack1 :: kgRoExtBufs envCtx) with
        | some (senv2, eb0' :: roTail) =>
            ([52, 135, 134, 133, 132, 131, 130, 129, 128, 127, 126, 125, 26, 58, 34, 47, 13, 38,
              40, 50, 36, 22, 20, 0, 18, 32, 55, 10, 43, 16, 5, 8, 28, 24, 45, 3].map (extEnvGet senv2),
             roTail, eb0'.base, eb0'.len, eb0'.dq, eb0'.constBytes, eb0'.clobbered,
             lookupSlot 1552 .w128 eb0'.slots) =
            (k2Meta.loopSArgs c L0, kgRoExtBufs envCtx, ab0, 25440, .full, some stack1, b14PostWrSlots,
             some (.val (.v128 (L0 4))))
        | _ => False
    | _ => False := by rfl

private theorem b14_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} (c : BitVec 64)
    (hAlign : (ab 0).toNat % 16 = 0) (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hMemset : KyberKgSampleMemsetOk envCtx) (s0_1 s1_1 s2_1 s3_1 : KeccakState) {stack : List (BitVec 8)}
    (hLen : stack.length = 25440)
    (hSpK0 : SpillsMatch stack (mkLaneSpills k0SavedIdx s0_1 s1_1))
    (hSpK1 : SpillsMatch stack (k1Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s2_1 s3_1 k)))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b14PreWrSlots lo n = true → kgDisjointRange lo n 22376 712 = true →
        allDisjoint b14PostWrSlots lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (mkLaneSpills k0SavedIdx s0_1 s1_1) →
      SpillsMatch stack' (mkLaneSpills k1SavedIdx s2_1 s3_1) →
      SpillsMatch stack' (k2Meta.loopSpills (fun k => KeccakNeonDefs.dualLane s0_1 s1_1 k)) →
      (ptsTo (ab 0) .full stack' ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440) post tailPost 15
          ((k2Meta.loopSArgs c (fun k => KeccakNeonDefs.dualLane s0_1 s1_1 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) []) :
    (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440) post tailPost 14
        ((k1Meta.exitSArgs c (fun k => KeccakNeonDefs.dualLane s2_1 s3_1 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) [] := by
  let bases := kgBasesFn (ab 0) envCtx
  set L0 := fun k => KeccakNeonDefs.dualLane s0_1 s1_1 k
  set L1 := fun k => KeccakNeonDefs.dualLane s2_1 s3_1 k
  refine arm64WpPromotedBlock_of_wpBlockTerm_kept25440 ?_
  refine wpBlockTerm_enter_arm64 (kgBlk_getElem? 14 rfl) ?_
  rw [← List.map_reverse, show (kgBlk 14).ops = ((kgBlk 14).ops.take 56) ++ (Op.call 0 1 [33, 29, 27] :: (kgBlk 14).ops.drop 57) from rfl]
  have hPre := b14_pre_step_ok (ab 0) envCtx c L1 stack
  cases hSt1 : stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk 14).ops.take 56) (k1Meta.exitSArgs c L1).reverse
      (mkKgExtBuf (ab 0) none (k1Meta.exitSpills L1) [] stack :: kgRoExtBufs envCtx) with
  | none => simp [hSt1] at hPre
  | some p1 =>
    rcases p1 with ⟨senv1, b1s⟩; cases b1s with
    | nil => simp [hSt1] at hPre
    | cons eb1 ro1 =>
      simp only [hSt1, Prod.mk.injEq] at hPre
      rcases hPre with ⟨hCallA1, rfl, hB1, hL1, hD1, hCb1, hWr1, hK1Lk⟩
      refine wpOps_kgExt_seg hAlign hLen hSpK1 (cache8Match_nil _ _)
        (MlKemV5SymEngine.extEnvMatches_map_eval rfl) hSt1 hB1 hL1 hD1 hCb1 fun env1 stack1 hEnv1 hLen1 hPres1 hM1 => ?_
      rw [hWr1] at hPres1
      have hSpK1_1 : SpillsMatch stack1 (mkLaneSpillsFn k1SavedIdx L1) := spillsMatch_of_lookupSlot_eq hM1 hLen1 hK1Lk
      have hCallEv : envGetList env1 [33, 29, 27] =
          [.int .w64 (ab 0 + BitVec.ofNat 64 22376), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 712)] := by
        have hM := MlKemV5SymEngine.extEnvGetList_matches hEnv1 [33, 29, 27]
        rw [hCallA1] at hM; rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hM]; rfl
      refine wpOps_call_memset_full hBase hMemset hLen1 (by omega) (by omega) hCallEv fun retVal => ?_
      set stack2 := updateBytes stack1 22376 (List.replicate 712 0#8)
      have hEnd2 : 22376 + (List.replicate 712 0#8).length ≤ stack1.length := by rw [List.length_replicate, hLen1]; omega
      have hLen2 : stack2.length = 25440 := by rw [MlKemV5SymEngine.updateBytes_length hEnd2, hLen1]
      have hPres12 : ∀ lo n, kgDisjointRange lo n 22376 712 = true → (stack2.drop lo).take n = (stack1.drop lo).take n := by
        intro lo n hD; simp only [kgDisjointRange, MlKemV5SymEngine.disjointRange_iff] at hD
        exact MlKemV5SymEngine.updateBytes_slice_disjoint (off' := lo) (len' := n) hEnd2 (by rw [List.length_replicate]; omega)
      have hSpK0_2 : SpillsMatch stack2 (mkLaneSpillsFn k0SavedIdx L0) :=
        spillsMatch_preserved (wr := [(22376, 712)]) (fun lo n hD => hPres12 lo n (by simpa [allDisjoint] using hD))
          (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (by decide : ∀ x ∈ k0SavedIdx, allDisjoint [(22376, 712)] x.1 16 = true) q hq)
          (spillsMatch_preserved hPres1 (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (by decide : ∀ x ∈ k0SavedIdx, allDisjoint b14PreWrSlots x.1 16 = true) q hq) hSpK0)
      have hPost := b14_post_step_ok (ab 0) envCtx c retVal L0 L1 stack stack2
      rw [hSt1] at hPost; dsimp only at hPost
      cases hSt2 : stepKgExtOps kgExtCfgAny kgSymMap kgAllocaMap ((kgBlk 14).ops.drop 57) (.val retVal :: senv1)
          (mkKgExtBuf (ab 0) none (mkLaneSpillsFn k0SavedIdx L0) [] stack2 :: kgRoExtBufs envCtx) with
      | none => rw [hSt2] at hPost; exact hPost.elim
      | some p2 =>
        rcases p2 with ⟨senv2, b2s⟩; cases b2s with
        | nil => rw [hSt2] at hPost; exact hPost.elim
        | cons eb2 ro2 =>
          rw [hSt2] at hPost; dsimp only at hPost; simp only [Prod.mk.injEq] at hPost
          rcases hPost with ⟨hBrA2, rfl, hB2, hL2, hD2, hCb2, hWr2, hLk1552⟩
          rw [show (kgBlk 14).ops.drop 57 = (kgBlk 14).ops.drop 57 ++ [] from (List.append_nil _).symm]
          refine wpOps_kgExt_seg (ecfg := kgExtCfgAny) hAlign hLen2 hSpK0_2 (cache8Match_nil _ _)
            (List.Forall₂.cons (a := .val retVal) (b := retVal) (by rfl : ExtVal.Matches bases (.val retVal) retVal) hEnv1)
            hSt2 hB2 hL2 hD2 hCb2 fun env2 stack3 hEnv2 hLen3 hPres3 hM2 => ?_
          rw [hWr2] at hPres3
          have hTerm14 : (kgBlk 14).term = .br 15 [52, 135, 134, 133, 132, 131, 130, 129, 128,
              127, 126, 125, 26, 58, 34, 47, 13, 38, 40, 50, 36, 22, 20, 0, 18, 32, 55, 10, 43, 16, 5, 8, 28, 24, 45, 3] := rfl
          simp only [wpOps, hTerm14, wpTerm]
          have hBrEv : envGetList env2 [52, 135, 134, 133, 132, 131, 130, 129, 128,
              127, 126, 125, 26, 58, 34, 47, 13, 38, 40, 50, 36, 22, 20, 0, 18, 32, 55, 10, 43, 16, 5, 8, 28, 24, 45, 3] =
              (k2Meta.loopSArgs c L0).map (ExtVal.eval bases) := by
            have hM := MlKemV5SymEngine.extEnvGetList_matches hEnv2 [52, 135, 134, 133, 132, 131, 130, 129, 128,
              127, 126, 125, 26, 58, 34, 47, 13, 38, 40, 50, 36, 22, 20, 0, 18, 32, 55, 10, 43, 16, 5, 8, 28, 24, 45, 3]
            rw [hBrA2] at hM; exact MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hM
          rw [hBrEv]
          refine wpBlockTerm_of_arm64WpPromotedBlock_kept25440 hBase ?_
          exact hCont stack3 hLen3
            (fun lo n h1 h2 h3 => (hPres3 lo n h3).trans ((hPres12 lo n h2).trans (hPres1 lo n h1)))
            (spillsMatch_preserved hPres3 (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (by decide : ∀ x ∈ k0SavedIdx, allDisjoint b14PostWrSlots x.1 16 = true) q hq) hSpK0_2)
            (spillsMatch_preserved hPres3 (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (by decide : ∀ x ∈ k1SavedIdx, allDisjoint b14PostWrSlots x.1 16 = true) q hq)
              (spillsMatch_preserved (wr := [(22376, 712)]) (fun lo n hD => hPres12 lo n (by simpa [allDisjoint] using hD))
                (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (by decide : ∀ x ∈ k1SavedIdx, allDisjoint [(22376, 712)] x.1 16 = true) q hq) hSpK1_1))
            (fun p hp => by
              simp only [k2Meta, KgKeccakMeta.loopSpills, List.map_cons, List.map_nil, List.mem_singleton] at hp; subst hp
              exact ⟨by dsimp only; decide, (hM2.get_slot128 hLk1552).2⟩)

/-! #### Parametric 168-byte SHAKE128 Squeeze Decoder & Single-Chain `Squeeze3` (`b34..b41 → b43`) -/

private def squeeze168C16 (base : Nat) (hi : Bool) (L : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  (List.range 10).map fun k =>
    (base + 16 * k,
     if hi then Ntt768SimdBase.simdZip2_2d (L (2 * k)) (L (2 * k + 1))
     else Ntt768SimdBase.simdZip1_2d (L (2 * k)) (L (2 * k + 1)))

private def squeeze168C8 (base : Nat) (hi : Bool) (L : Nat → BitVec 128) : List (Nat × ExtVal) :=
  [(base + 160, .val (.int .w64 (if hi then
      ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (L 20) 1).zeroExtend 128).truncate 64
    else (L 20).truncate 64)))]

private theorem leBytes64_eq_unpackLane64 (w : BitVec 64) : leBytes64 w = CryptoGames.SHA3.unpackLane64 w := by
  simp [Arm64.leBytes64, CryptoGames.SHA3.unpackLane64]; bv_solve

private theorem encodeLE_w128_take8 (v : BitVec 128) :
    (Val.encodeLE .w128 (.v128 v)).take 8 = Val.encodeLE .w64 (.int .w64 (v.extractLsb' 0 64)) := rfl

private theorem encodeLE_w128_drop8 (v : BitVec 128) :
    (Val.encodeLE .w128 (.v128 v)).drop 8 = Val.encodeLE .w64 (.int .w64 (v.extractLsb' 64 64)) := rfl

private theorem leBytes128_simdZip_dualLane (sA sB : KeccakState) (hi : Bool) (k : Nat) :
    leBytes128 (if hi then Ntt768SimdBase.simdZip2_2d (KeccakNeonDefs.dualLane sA sB (2 * k)) (KeccakNeonDefs.dualLane sA sB (2 * k + 1))
                else Ntt768SimdBase.simdZip1_2d (KeccakNeonDefs.dualLane sA sB (2 * k)) (KeccakNeonDefs.dualLane sA sB (2 * k + 1))) =
      CryptoGames.SHA3.unpackLane64 ((if hi then sB else sA).getD (2 * k) 0#64) ++
      CryptoGames.SHA3.unpackLane64 ((if hi then sB else sA).getD (2 * k + 1) 0#64) := by
  set v := if hi then Ntt768SimdBase.simdZip2_2d (KeccakNeonDefs.dualLane sA sB (2 * k)) (KeccakNeonDefs.dualLane sA sB (2 * k + 1))
           else Ntt768SimdBase.simdZip1_2d (KeccakNeonDefs.dualLane sA sB (2 * k)) (KeccakNeonDefs.dualLane sA sB (2 * k + 1))
  have hSplit : leBytes128 v = leBytes64 (v.extractLsb' 0 64) ++ leBytes64 (v.extractLsb' 64 64) := by
    rw [← encodeLE_w128_eq_leBytes128, ← encodeLE_w64_eq_leBytes64, ← encodeLE_w64_eq_leBytes64,
        ← encodeLE_w128_take8, ← encodeLE_w128_drop8, List.take_append_drop]
  have hL0 : v.extractLsb' 0 64 = (if hi then sB else sA).getD (2 * k) 0#64 := by
    change LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 0 = _
    cases hi <;> simp [v, Ntt768SimdBase.lane64_simdZip1_2d, Ntt768SimdBase.lane64_simdZip2_2d, KeccakNeonDefs.lane64_dualLane]
  have hL1 : v.extractLsb' 64 64 = (if hi then sB else sA).getD (2 * k + 1) 0#64 := by
    change LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1 = _
    cases hi <;> simp [v, Ntt768SimdBase.lane64_simdZip1_2d, Ntt768SimdBase.lane64_simdZip2_2d, KeccakNeonDefs.lane64_dualLane]
  rw [hSplit, hL0, hL1, leBytes64_eq_unpackLane64, leBytes64_eq_unpackLane64]

private theorem leBytes64_lane20_dualLane (sA sB : KeccakState) (hi : Bool) :
    leBytes64 (if hi then
        ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (KeccakNeonDefs.dualLane sA sB 20) 1).zeroExtend 128).truncate 64
      else (KeccakNeonDefs.dualLane sA sB 20).truncate 64) =
      CryptoGames.SHA3.unpackLane64 ((if hi then sB else sA).getD 20 0#64) := by
  rw [leBytes64_eq_unpackLane64]; congr 1
  cases hi
  · simpa [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64] using KeccakNeonDefs.lane64_dualLane sA sB 20 0
  · have h1 := KeccakNeonDefs.lane64_dualLane sA sB 20 1
    simp only [h1, Fin.val_one, Nat.one_ne_zero, ite_false]; bv_solve

private theorem slice168_of_squeeze168 {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {base : Nat} {hi : Bool} {sA sB : KeccakState}
    (h16 : SpillsMatch stack (squeeze168C16 base hi (fun k => KeccakNeonDefs.dualLane sA sB k)))
    (h8 : Cache8Match bases stack (squeeze168C8 base hi (fun k => KeccakNeonDefs.dualLane sA sB k))) :
    (stack.drop base).take 168 = keccakExtractRate 21 (if hi then sB else sA) := by
  have hChunk : ∀ k < 10, (stack.drop (base + 16 * k)).take 16 =
      CryptoGames.SHA3.unpackLane64 ((if hi then sB else sA).getD (2 * k) 0#64) ++
      CryptoGames.SHA3.unpackLane64 ((if hi then sB else sA).getD (2 * k + 1) 0#64) := fun k hk => by
    rw [← leBytes128_simdZip_dualLane sA sB hi k, ← encodeLE_w128_eq_leBytes128]
    exact (h16 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)).2
  have hTail : (stack.drop (base + 160)).take 8 = CryptoGames.SHA3.unpackLane64 ((if hi then sB else sA).getD 20 0#64) := by
    have hS := (h8 _ List.mem_cons_self).2.2
    rw [hS]; simp only [ExtVal.eval, encodeLE_w64_eq_leBytes64]; exact leBytes64_lane20_dualLane sA sB hi
  have hFold : ∀ a n1 n2, (stack.drop a).take (n1 + n2) = (stack.drop a).take n1 ++ (stack.drop (a + n1)).take n2 :=
    fun a n1 n2 => by rw [List.take_add, List.drop_drop]
  rw [SampleNttLoopDefs.keccakExtractRate_21_eq,
      show (168 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 8))))))))) from rfl]
  simp only [hFold]
  have c0 := hChunk 0 (by decide); have c1 := hChunk 1 (by decide); have c2 := hChunk 2 (by decide)
  have c3 := hChunk 3 (by decide); have c4 := hChunk 4 (by decide); have c5 := hChunk 5 (by decide)
  have c6 := hChunk 6 (by decide); have c7 := hChunk 7 (by decide); have c8 := hChunk 8 (by decide)
  have c9 := hChunk 9 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.add_assoc] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 ⊢
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, hTail]; simp [List.append_assoc]

private theorem slice168_lo_of_squeeze168 {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {base : Nat} {sA sB : KeccakState}
    (h16 : SpillsMatch stack (squeeze168C16 base false (fun k => KeccakNeonDefs.dualLane sA sB k)))
    (h8 : Cache8Match bases stack (squeeze168C8 base false (fun k => KeccakNeonDefs.dualLane sA sB k))) :
    (stack.drop base).take 168 = keccakExtractRate 21 sA := by
  simpa only [Bool.false_eq_true, ite_false] using slice168_of_squeeze168 (hi := false) h16 h8

private theorem slice168_hi_of_squeeze168 {bases : Nat → BitVec 64} {stack : List (BitVec 8)}
    {base : Nat} {sA sB : KeccakState}
    (h16 : SpillsMatch stack (squeeze168C16 base true (fun k => KeccakNeonDefs.dualLane sA sB k)))
    (h8 : Cache8Match bases stack (squeeze168C8 base true (fun k => KeccakNeonDefs.dualLane sA sB k))) :
    (stack.drop base).take 168 = keccakExtractRate 21 sB := by
  simpa only [ite_true] using slice168_of_squeeze168 (hi := true) h16 h8

private def b36EntrySArgs (c : BitVec 64) (L0 L2 L3 L5 : Nat → BitVec 128) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .val (.int .w64 0#64), .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .val (.v128 (Ntt768SimdBase.simdZip1_2d (L3 8) (L3 9))),
    .ptr 0 21336, .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64), .val (.v128 (L3 0)),
    .val (.int .w64 c), .val (.v128 (L3 16)), .val (.v128 (L0 2)), .val (.v128 (L3 1)),
    .val (.v128 (L2 9)), .val (.v128 (L5 2)), .val (.v128 (L3 3)), .val (.v128 (L0 9)),
    .val (.v128 (L5 11)), .val (.v128 (L3 2)), .val (.v128 (L3 17)), .val (.v128 (L0 18)),
    .val (.v128 (Ntt768SimdBase.simdZip1_2d (L3 10) (L3 11))),
    .val (.v128 (Ntt768SimdBase.simdZip1_2d (L3 12) (L3 13))),
    .val (.v128 (L3 13)), .val (.v128 (L3 4)), .val (.v128 (L3 11)), .val (.v128 (L3 5)),
    .val (.v128 (L3 12)), .val (.v128 (L3 7)), .val (.v128 (L3 18)), .val (.v128 (L3 14)),
    .val (.v128 (L0 8)), .val (.v128 (L3 19)), .val (.v128 (L2 8)), .val (.v128 (L3 9)),
    .val (.v128 (L3 15)), .val (.v128 (L3 8)),
    .val (.v128 (Ntt768SimdBase.simdZip2_2d (L0 0) (L0 1))), .val (.v128 (L3 10)) ]

private def b38EntrySArgs (c : BitVec 64) (L1 L3 L4 L5 : Nat → BitVec 128) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .val (.int .w64 0#64), .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .ptr 0 21336, .val (.int .w64 544#64),
    .ptr 0 23515, .val (.int .w64 256#64), .val (.v128 (L3 0)), .val (.int .w64 c),
    .val (.v128 (L1 3)), .val (.v128 (L3 1)), .val (.v128 (L5 3)), .val (.v128 (L5 18)),
    .val (.v128 (L5 2)), .val (.v128 (L5 11)), .val (.v128 (L1 4)), .val (.v128 (L5 11)),
    .val (.v128 (L3 2)), .val (.v128 (L3 17)), .val (.v128 (L3 16)), .val (.v128 (L1 12)),
    .val (.v128 (Ntt768SimdBase.simdZip1_2d (L1 8) (L1 9))), .val (.v128 (L4 8)),
    .val (.v128 (L1 2)), .val (.v128 (L5 14)), .val (.v128 (L5 19)), .val (.v128 (L3 12)),
    .val (.v128 (L1 8)), .val (.v128 (L3 18)), .val (.v128 (L1 5)), .val (.v128 (L5 17)),
    .val (.v128 (L1 7)), .val (.v128 (L1 9)), .val (.v128 (L1 10)), .val (.v128 (L1 6)),
    .val (.v128 (L3 20)), .val (.v128 (Ntt768SimdBase.simdZip1_2d (L1 6) (L1 7))) ]

private def b40EntrySArgs (c : BitVec 64) (L3 L4 L5 : Nat → BitVec 128) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .val (.int .w64 0#64), .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .val (.v128 (Ntt768SimdBase.simdZip2_2d (L4 4) (L4 5))),
    .ptr 0 21336, .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64), .val (.v128 (L3 0)),
    .val (.int .w64 c), .val (.v128 (L3 1)), .val (.v128 (L5 3)), .val (.v128 (L5 18)),
    .val (.v128 (L5 13)), .val (.v128 (L5 11)), .val (.v128 (L5 12)), .val (.v128 (L3 2)),
    .val (.v128 (L3 17)), .val (.v128 (L3 16)),
    .val (.v128 (Ntt768SimdBase.simdZip2_2d (L4 2) (L4 3))),
    .val (.v128 (L4 8)), .val (.v128 (L5 14)), .val (.v128 (L5 19)), .val (.v128 (L3 12)),
    .val (.v128 (L3 18)), .val (.v128 (L5 6)), .val (.v128 (L5 17)), .val (.v128 (L4 7)),
    .val (.v128 (L5 9)), .val (.v128 (Ntt768SimdBase.simdZip2_2d (L4 0) (L4 1))), .val (.v128 (L3 20)) ]

private def b43EntrySArgs (c : BitVec 64) (L3 L5 : Nat → BitVec 128) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .val (.int .w64 0#64), .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .val (.v128 (L3 22)), .ptr 0 21083,
    .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64), .val (.v128 (L3 0)),
    .val (.int .w64 c), .val (.v128 (L3 1)), .val (.v128 (L3 2)), .val (.v128 (L3 17)),
    .val (.v128 (L3 16)), .val (.v128 (L5 20)), .val (.v128 (L3 12)), .val (.v128 (L3 18)),
    .val (.v128 (L5 6)), .val (.v128 (L5 12)), .val (.v128 (L5 19)), .val (.v128 (L3 20)), .val (.v128 (L5 13)) ]

private def sqSpWr3435Idx : List (Nat × Nat) :=
  [(1104, 0), (1168, 21), (1664, 22), (1696, 17), (1872, 16), (1952, 23), (2064, 10), (2320, 9),
   (1040, 20), (1728, 18), (1904, 8), (2016, 2), (2080, 1), (2208, 19), (2240, 14), (2272, 24)]

private def sqInL1Q2Idx : List (Nat × Nat) :=
  [(624, 0), (656, 2), (672, 7), (688, 3), (704, 9), (784, 10), (848, 12),
   (1296, 5), (1312, 6), (1440, 1), (1456, 8), (1840, 4)]

private def sqInL1Q3Idx : List (Nat × Nat) :=
  [(640, 20), (784, 10), (800, 15), (816, 11), (832, 17), (848, 12),
   (864, 18), (880, 13), (1568, 16), (1584, 19), (1600, 14)]

private def sqInL5Q3Idx : List (Nat × Nat) :=
  [(1104, 0), (1712, 12), (1856, 15), (1872, 16), (1888, 7), (1904, 8), (2064, 10),
   (2080, 1), (2176, 5), (2192, 13), (2224, 6), (2320, 9), (2336, 4)]

private def sqInL4Q4Idx : List (Nat × Nat) :=
  [(160, 20), (288, 10), (320, 15), (336, 16), (352, 6), (368, 11), (416, 13),
   (1328, 17), (1344, 12), (1360, 18), (1376, 19), (1392, 14), (1920, 9)]

private def sqInL5Q4Idx : List (Nat × Nat) :=
  [(1040, 20), (1104, 0), (1856, 15), (1872, 16), (1888, 7), (1904, 8),
   (2016, 2), (2064, 10), (2080, 1), (2176, 5), (2336, 4)]

private def sqAllWrBoxes : List (Nat × Nat) :=
  (21072, 2016) :: k5SavedIdx.map fun p => (p.1, 16)

private def sqQ1WrBoxes : List (Nat × Nat) :=
  [(21072, 160), (21240, 160), (21408, 64)] ++ sqSpWr3435Idx.map fun p => (p.1, 16)

private def sqQ2WrBoxes : List (Nat × Nat) :=
  [(21400, 8), (21472, 264), (21744, 384), (22584, 16)]

private def sqQ3WrBoxes : List (Nat × Nat) :=
  [(22128, 280), (22416, 160), (22600, 152)]

private def sqQ4WrBoxes : List (Nat × Nat) :=
  [(21232, 8), (21736, 8), (22408, 8), (22576, 8), (22752, 336), (1936, 16)]

private def sqQ1OutC16 (L0 L2 L3 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  squeeze168C16 21072 false L0 ++ squeeze168C16 21240 false L2 ++ (squeeze168C16 21408 false L3).take 4

private def sqQ2OutC16 (L0 L1 L2 L3 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  (squeeze168C16 21408 false L3).drop 4 ++ squeeze168C16 21576 true L0 ++
  squeeze168C16 21744 true L2 ++ squeeze168C16 21912 true L3 ++
  (squeeze168C16 22080 false L1).take 3 ++ (squeeze168C16 22584 true L1).take 1

private def sqQ2OutC8 (L2 L3 : Nat → BitVec 128) : List (Nat × ExtVal) :=
  squeeze168C8 21240 false L2 ++ squeeze168C8 21408 false L3 ++
  squeeze168C8 21744 true L2 ++ squeeze168C8 21912 true L3

private def sqQ3OutC16 (L1 L4 L5 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  (squeeze168C16 22080 false L1).drop 3 ++ squeeze168C16 22248 false L4 ++
  squeeze168C16 22416 false L5 ++ (squeeze168C16 22584 true L1).drop 1

private def sqQ3OutC8 (L1 : Nat → BitVec 128) : List (Nat × ExtVal) :=
  squeeze168C8 22080 false L1 ++ squeeze168C8 22584 true L1

private def sqQ4OutC16 (L4 L5 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  squeeze168C16 22752 true L4 ++ squeeze168C16 22920 true L5

private def sqQ4OutC8 (L0 L4 L5 : Nat → BitVec 128) : List (Nat × ExtVal) :=
  squeeze168C8 21072 false L0 ++ squeeze168C8 21576 true L0 ++ squeeze168C8 22248 false L4 ++
  squeeze168C8 22416 false L5 ++ squeeze168C8 22752 true L4 ++ squeeze168C8 22920 true L5

set_option maxRecDepth 2048 in
private theorem sqQ1_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (L0 L2 L3 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none, none] 34 36
      (k5Meta.exitSArgs c L5) (b36EntrySArgs c L0 L2 L3 L5) none
      (mkLaneSpillsFn (k0SavedIdx.filter fun p => p.2 < 20) L0 ++
       mkLaneSpillsFn (k2SavedIdx.filter fun p => p.2 < 20) L2 ++
       mkLaneSpillsFn (k3SavedIdx.filter fun p => p.2 < 20) L3)
      [(152, .ptr 0 21336)] sqQ1WrBoxes
      (mkLaneSpillsFn sqSpWr3435Idx L5 ++ sqQ1OutC16 L0 L2 L3) [] [] stack := ⟨by rfl_kernel⟩

set_option maxRecDepth 2048 in
private theorem sqQ2_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (L0 L1 L2 L3 L4 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none, none] 36 38
      (b36EntrySArgs c L0 L2 L3 L5) (b38EntrySArgs c L1 L3 L4 L5) none
      (mkLaneSpillsFn (k0SavedIdx.filter fun p => p.2 < 20) L0 ++
       mkLaneSpillsFn sqInL1Q2Idx L1 ++ mkLaneSpillsFn k2SavedIdx L2 ++
       [(1056, L3 20), (1760, L3 6), (1824, L4 8), (1696, L5 17), (1728, L5 18),
        (2160, L5 3), (2208, L5 19), (2240, L5 14)])
      [] sqQ2WrBoxes (sqQ2OutC16 L0 L1 L2 L3) (sqQ2OutC8 L2 L3) [] stack := ⟨by rfl_kernel⟩

set_option maxRecDepth 2048 in
private theorem sqQ3_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (L1 L3 L4 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none, none] 38 40
      (b38EntrySArgs c L1 L3 L4 L5) (b40EntrySArgs c L3 L4 L5) none
      (mkLaneSpillsFn sqInL1Q3Idx L1 ++ mkLaneSpillsFn (k4SavedIdx.filter fun p => p.2 < 20) L4 ++
       mkLaneSpillsFn sqInL5Q3Idx L5)
      [] sqQ3WrBoxes (sqQ3OutC16 L1 L4 L5) (sqQ3OutC8 L1) [] stack := ⟨by rfl_kernel⟩

set_option maxRecDepth 2048 in
private theorem sqQ4_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : BitVec 64)
    (L0 L3 L4 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none, none] 40 43
      (b40EntrySArgs c L3 L4 L5) (b43EntrySArgs c L3 L5) none
      ([(768, L0 20), (2144, L3 22)] ++ mkLaneSpillsFn sqInL4Q4Idx L4 ++ mkLaneSpillsFn sqInL5Q4Idx L5)
      [(144, .ptr 0 21083)] sqQ4WrBoxes
      ((1936, L5 11) :: sqQ4OutC16 L4 L5) (sqQ4OutC8 L0 L4 L5) [] stack := ⟨by rfl_kernel⟩

private theorem allDisjoint_sub_boxes {bs1 bs2 : List (Nat × Nat)} {lo n : Nat}
    (hSub : bs1.all (fun b => bs2.any (fun c => Nat.ble c.1 b.1 && Nat.ble (b.1 + b.2) (c.1 + c.2))) = true)
    (h : allDisjoint bs2 lo n = true) : allDisjoint bs1 lo n = true := by
  simp only [allDisjoint, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
    MlKemV5SymEngine.disjointRange_iff] at hSub h ⊢
  intro b hb; rcases hSub b hb with ⟨c, hc, h1, h2⟩; have := h c hc; omega

private theorem allDisjoint_append_left {a b : List (Nat × Nat)} {lo n : Nat}
    (h : allDisjoint (a ++ b) lo n = true) : allDisjoint a lo n = true := by
  simp only [allDisjoint, List.all_append, Bool.and_eq_true] at h; exact h.1

private theorem allDisjoint_append_right {a b : List (Nat × Nat)} {lo n : Nat}
    (h : allDisjoint (a ++ b) lo n = true) : allDisjoint b lo n = true := by
  simp only [allDisjoint, List.all_append, Bool.and_eq_true] at h; exact h.2

private theorem squeeze168C16_preserved {st st' : List (BitVec 8)} {wr : List (Nat × Nat)}
    {base : Nat} {hi : Bool} {L : Nat → BitVec 128}
    (hPres : ∀ lo n, allDisjoint wr lo n = true → (st'.drop lo).take n = (st.drop lo).take n)
    (hDisj : (List.range 10).all (fun k => allDisjoint wr (base + 16 * k) 16) = true)
    (hM : SpillsMatch st (squeeze168C16 base hi L)) :
    SpillsMatch st' (squeeze168C16 base hi L) :=
  spillsMatch_preserved hPres (fun p hp => by
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    exact List.all_eq_true.mp hDisj k hk) hM

private theorem squeeze168C16_slice_preserved {st st' : List (BitVec 8)} {wr : List (Nat × Nat)}
    {base m : Nat} {hi : Bool} {L : Nat → BitVec 128}
    (hPres : ∀ lo n, allDisjoint wr lo n = true → (st'.drop lo).take n = (st.drop lo).take n)
    (hDisj : (List.range m).all (fun k => allDisjoint wr (base + 16 * k) 16) = true)
    (hM : SpillsMatch st ((squeeze168C16 base hi L).take m)) :
    SpillsMatch st' ((squeeze168C16 base hi L).take m) :=
  spillsMatch_preserved hPres (fun p hp => by
    rw [squeeze168C16, ← List.map_take, List.take_range] at hp
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    exact List.all_eq_true.mp hDisj k (List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hk) (Nat.min_le_left _ _)))) hM

private theorem squeeze168C16_drop_preserved {st st' : List (BitVec 8)} {wr : List (Nat × Nat)}
    {base m : Nat} {hi : Bool} {L : Nat → BitVec 128}
    (hPres : ∀ lo n, allDisjoint wr lo n = true → (st'.drop lo).take n = (st.drop lo).take n)
    (hDisj : ((List.range 10).drop m).all (fun k => allDisjoint wr (base + 16 * k) 16) = true)
    (hM : SpillsMatch st ((squeeze168C16 base hi L).drop m)) :
    SpillsMatch st' ((squeeze168C16 base hi L).drop m) :=
  spillsMatch_preserved hPres (fun p hp => by
    rw [squeeze168C16, ← List.map_drop] at hp
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    exact List.all_eq_true.mp hDisj k hk) hM

private theorem cache8Match_preserved {bases : Nat → BitVec 64} {st st' : List (BitVec 8)}
    {wr : List (Nat × Nat)} {c8 : List (Nat × ExtVal)}
    (hPres : ∀ lo n, allDisjoint wr lo n = true → (st'.drop lo).take n = (st.drop lo).take n)
    (hDisj : ∀ p ∈ c8, allDisjoint wr p.1 8 = true)
    (hM : Cache8Match bases st c8) : Cache8Match bases st' c8 := fun p hp =>
  let ⟨h1, h2, h3⟩ := hM p hp
  ⟨h1, h2, (hPres p.1 8 (hDisj p hp)).trans h3⟩

private theorem squeeze168C8_preserved {bases : Nat → BitVec 64} {st st' : List (BitVec 8)}
    {wr : List (Nat × Nat)} {base : Nat} {hi : Bool} {L : Nat → BitVec 128}
    (hPres : ∀ lo n, allDisjoint wr lo n = true → (st'.drop lo).take n = (st.drop lo).take n)
    (hDisj : allDisjoint wr (base + 160) 8 = true)
    (hM : Cache8Match bases st (squeeze168C8 base hi L)) :
    Cache8Match bases st' (squeeze168C8 base hi L) :=
  cache8Match_preserved hPres (fun p hp => by
    simp only [squeeze168C8, List.mem_singleton] at hp; subst hp; exact hDisj) hM

private theorem squeeze3_bufReaches {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv} (c : BitVec 64)
    {seedPtr outPtr : BitVec 64} {rho sigma : List (BitVec 8)} (hAlign : (ab 0).toNat % 16 = 0)
    (s0_1 s1_1 s2_1 s3_1 s0_2 s1_2 s0_3 s1_3 s2_2 s3_2 s2_3 s3_3 : KeccakState) {stack : List (BitVec 8)}
    (hP : KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack)
    (hSp0 : SpillsMatch stack (mkLaneSpills (k0SavedIdx.filter fun p => p.2 < 21) s0_1 s1_1))
    (hSp1 : SpillsMatch stack (mkLaneSpills (k1SavedIdx.filter fun p => p.2 < 21) s2_1 s3_1))
    (hSp2 : SpillsMatch stack (mkLaneSpills k2SavedIdx s0_2 s1_2))
    (hSp3 : SpillsMatch stack (mkLaneSpills k3SavedIdx s0_3 s1_3))
    (hSp4 : SpillsMatch stack (mkLaneSpills k4SavedIdx s2_2 s3_2))
    (hSp5 : SpillsMatch stack (k5Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s2_3 s3_3 k)))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint sqAllWrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (mkLaneSpills k3SavedIdx s0_3 s1_3) →
      SpillsMatch stack' (mkLaneSpills k5SavedIdx s2_3 s3_3) →
      (stack'.drop 21072).take 504 = keccakExtractRate 21 s0_1 ++ keccakExtractRate 21 s0_2 ++ keccakExtractRate 21 s0_3 →
      (stack'.drop 21576).take 504 = keccakExtractRate 21 s1_1 ++ keccakExtractRate 21 s1_2 ++ keccakExtractRate 21 s1_3 →
      (stack'.drop 22080).take 504 = keccakExtractRate 21 s2_1 ++ keccakExtractRate 21 s2_2 ++ keccakExtractRate 21 s2_3 →
      (stack'.drop 22584).take 504 = keccakExtractRate 21 s3_1 ++ keccakExtractRate 21 s3_2 ++ keccakExtractRate 21 s3_3 →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 43
        ((b43EntrySArgs c (fun k => KeccakNeonDefs.dualLane s0_3 s1_3 k)
          (fun k => KeccakNeonDefs.dualLane s2_3 s3_3 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 34
      ((k5Meta.exitSArgs c (fun k => KeccakNeonDefs.dualLane s2_3 s3_3 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  set L0 := fun k => KeccakNeonDefs.dualLane s0_1 s1_1 k
  set L1 := fun k => KeccakNeonDefs.dualLane s2_1 s3_1 k
  set L2 := fun k => KeccakNeonDefs.dualLane s0_2 s1_2 k
  set L3 := fun k => KeccakNeonDefs.dualLane s0_3 s1_3 k
  set L4 := fun k => KeccakNeonDefs.dualLane s2_2 s3_2 k
  set L5 := fun k => KeccakNeonDefs.dualLane s2_3 s3_3 k
  have hSubSp : ∀ {idx1 idx2 : List (Nat × Nat)} {L : Nat → BitVec 128} {st : List (BitVec 8)},
      idx1.all (fun x => idx2.any (fun y => Nat.beq x.1 y.1 && Nat.beq x.2 y.2)) = true →
      SpillsMatch st (mkLaneSpillsFn idx2 L) → SpillsMatch st (mkLaneSpillsFn idx1 L) := by
    intro idx1 idx2 L st hS hM p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hS
    rcases hS q hq with ⟨y, hy, h1, h2⟩
    have hEq : q = y := Prod.ext h1 h2
    exact hM _ (List.mem_map.mpr ⟨y, hy, by rw [hEq]⟩)
  have hPresIdx : ∀ {wr idx : List (Nat × Nat)} {L : Nat → BitVec 128} {st st' : List (BitVec 8)},
      (∀ lo n, allDisjoint wr lo n = true → (st'.drop lo).take n = (st.drop lo).take n) →
      idx.all (fun x => allDisjoint wr x.1 16) = true →
      SpillsMatch st (mkLaneSpillsFn idx L) → SpillsMatch st' (mkLaneSpillsFn idx L) := fun hP' hD hM =>
    spillsMatch_preserved hP' (fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact List.all_eq_true.mp hD q hq) hM
  have hIn8_1 : Cache8Match (kgBasesFn (ab 0) envCtx) stack [(152, .ptr 0 21336)] := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by decide, rfl, by simpa [ExtVal.eval, kgBasesFn, encodeLE_w64_eq_leBytes64] using hP.ptr_152⟩
  refine bufReaches_kgPath hAlign hP.len_eq (sqQ1_path_ok (ab 0) envCtx c L0 L2 L3 L5 stack)
    (fun _ _ h => nomatch h)
    (spillsMatch_append (spillsMatch_append (hSubSp rfl hSp0) (hSubSp rfl hSp2)) (hSubSp rfl hSp3))
    hIn8_1 (fun _ h => nomatch h) fun st36 hL36 hPres1 hOut16_1 _ => ?_
  have ⟨hSp3435, hS16_1⟩ := spillsMatch_append_elim hOut16_1
  have hK5_36 : SpillsMatch st36 (mkLaneSpillsFn (k5SavedIdx.filter fun p => p.1 != 1936) L5) := by
    have hK5Ex36 : SpillsMatch st36 (k5Meta.exitSpills L5) :=
      hPresIdx hPres1 (idx := k5Meta.exitSpillIdx) rfl hSp5
    exact hSubSp (idx2 := sqSpWr3435Idx ++ k5Meta.exitSpillIdx) rfl
      (by simpa [mkLaneSpillsFn, k5Meta, KgKeccakMeta.exitSpills, List.map_append] using spillsMatch_append hSp3435 hK5Ex36)
  have hInQ2 : SpillsMatch st36 (mkLaneSpillsFn (k0SavedIdx.filter fun p => p.2 < 20) L0 ++
      mkLaneSpillsFn sqInL1Q2Idx L1 ++ mkLaneSpillsFn k2SavedIdx L2 ++
      [(1056, L3 20), (1760, L3 6), (1824, L4 8), (1696, L5 17), (1728, L5 18), (2160, L5 3), (2208, L5 19), (2240, L5 14)]) := by
    have hTail : SpillsMatch st36 [(1056, L3 20), (1760, L3 6), (1824, L4 8), (1696, L5 17), (1728, L5 18), (2160, L5 3), (2208, L5 19), (2240, L5 14)] := by
      have h3 := hPresIdx hPres1 (idx := [(1056, 20), (1760, 6)]) rfl (hSubSp rfl hSp3)
      have h4 := hPresIdx hPres1 (idx := [(1824, 8)]) rfl (hSubSp rfl hSp4)
      have h5 := hSubSp (idx1 := [(1696, 17), (1728, 18), (2160, 3), (2208, 19), (2240, 14)]) rfl hK5_36
      simpa [mkLaneSpillsFn] using spillsMatch_append (spillsMatch_append h3 h4) h5
    exact spillsMatch_append (spillsMatch_append (spillsMatch_append
      (hPresIdx hPres1 rfl (hSubSp rfl hSp0))
      (hPresIdx hPres1 rfl (hSubSp rfl hSp1)))
      (hPresIdx hPres1 rfl hSp2)) hTail
  refine bufReaches_kgPath hAlign hL36 (sqQ2_path_ok (ab 0) envCtx c L0 L1 L2 L3 L4 L5 st36)
    (fun _ _ h => nomatch h) hInQ2 (cache8Match_nil _ _) (fun _ h => nomatch h) fun st38 hL38 hPres2 hOut16_2 hOut8_2 => ?_
  have hPres12 : ∀ lo n, allDisjoint (sqQ1WrBoxes ++ sqQ2WrBoxes) lo n = true → (st38.drop lo).take n = (stack.drop lo).take n :=
    fun lo n hD => (hPres2 lo n (allDisjoint_append_right hD)).trans (hPres1 lo n (allDisjoint_append_left hD))
  have hK5_38 : SpillsMatch st38 (mkLaneSpillsFn (k5SavedIdx.filter fun p => p.1 != 1936) L5) :=
    hPresIdx hPres2 rfl hK5_36
  refine bufReaches_kgPath hAlign hL38 (sqQ3_path_ok (ab 0) envCtx c L1 L3 L4 L5 st38)
    (fun _ _ h => nomatch h)
    (spillsMatch_append (spillsMatch_append
      (hPresIdx hPres12 rfl (hSubSp rfl hSp1))
      (hPresIdx hPres12 rfl (hSubSp rfl hSp4)))
      (hSubSp rfl hK5_38))
    (cache8Match_nil _ _) (fun _ h => nomatch h) fun st40 hL40 hPres3 hOut16_3 hOut8_3 => ?_
  have hPres123 : ∀ lo n, allDisjoint ((sqQ1WrBoxes ++ sqQ2WrBoxes) ++ sqQ3WrBoxes) lo n = true → (st40.drop lo).take n = (stack.drop lo).take n :=
    fun lo n hD => (hPres3 lo n (allDisjoint_append_right hD)).trans (hPres12 lo n (allDisjoint_append_left hD))
  have hK5_40 : SpillsMatch st40 (mkLaneSpillsFn (k5SavedIdx.filter fun p => p.1 != 1936) L5) :=
    hPresIdx hPres3 rfl hK5_38
  have hIn8_4 : Cache8Match (kgBasesFn (ab 0) envCtx) st40 [(144, .ptr 0 21083)] := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by decide, rfl, by
      rw [hPres123 144 8 rfl]
      simpa [ExtVal.eval, kgBasesFn, encodeLE_w64_eq_leBytes64] using hP.ptr_144⟩
  refine bufReaches_kgPath hAlign hL40 (sqQ4_path_ok (ab 0) envCtx c L0 L3 L4 L5 st40)
    (fun _ _ h => nomatch h)
    (spillsMatch_append (spillsMatch_append
      (spillsMatch_append (hPresIdx hPres123 (idx := [(768, 20)]) rfl (hSubSp rfl hSp0))
        (hPresIdx hPres123 (idx := [(2144, 22)]) rfl (hSubSp rfl hSp3)))
      (hPresIdx hPres123 rfl (hSubSp rfl hSp4)))
      (hSubSp rfl hK5_40))
    hIn8_4 (fun _ h => nomatch h) fun st43 hL43 hPres4 hOut16_4 hOut8_4 => ?_
  have hPresAll : ∀ lo n, allDisjoint sqAllWrBoxes lo n = true → (st43.drop lo).take n = (stack.drop lo).take n :=
    fun lo n hD => (hPres4 lo n (allDisjoint_sub_boxes rfl hD)).trans (hPres123 lo n (allDisjoint_sub_boxes rfl hD))
  have hPres34 : ∀ lo n, allDisjoint (sqQ3WrBoxes ++ sqQ4WrBoxes) lo n = true → (st43.drop lo).take n = (st38.drop lo).take n :=
    fun lo n hD => (hPres4 lo n (allDisjoint_append_right hD)).trans (hPres3 lo n (allDisjoint_append_left hD))
  have hPres234 : ∀ lo n, allDisjoint (sqQ2WrBoxes ++ (sqQ3WrBoxes ++ sqQ4WrBoxes)) lo n = true → (st43.drop lo).take n = (st36.drop lo).take n :=
    fun lo n hD => (hPres34 lo n (allDisjoint_append_right hD)).trans (hPres2 lo n (allDisjoint_append_left hD))
  have hK3_43 : SpillsMatch st43 (mkLaneSpills k3SavedIdx s0_3 s1_3) := hPresIdx hPresAll rfl hSp3
  have hK5_43 : SpillsMatch st43 (mkLaneSpills k5SavedIdx s2_3 s3_3) := by
    have h1936 : SpillsMatch st43 (mkLaneSpillsFn [(1936, 11)] L5) := fun p hp => by
      simp only [mkLaneSpillsFn, List.map_cons, List.map_nil, List.mem_singleton] at hp; subst hp
      exact hOut16_4 _ List.mem_cons_self
    exact hSubSp (idx2 := (1936, 11) :: k5SavedIdx.filter (fun p => p.1 != 1936)) rfl
      (by simpa [mkLaneSpillsFn, List.map_cons] using spillsMatch_append h1936 (hPresIdx hPres4 rfl hK5_40))
  dsimp only [sqQ1OutC16] at hS16_1; dsimp only [sqQ2OutC16] at hOut16_2
  dsimp only [sqQ3OutC16] at hOut16_3; dsimp only [sqQ2OutC8] at hOut8_2
  dsimp only [sqQ3OutC8] at hOut8_3; dsimp only [sqQ4OutC8] at hOut8_4
  have hS16_4 : SpillsMatch st43 (sqQ4OutC16 L4 L5) := spillsMatch_of_subset (fun _ hp => List.mem_cons_of_mem _ hp) hOut16_4
  dsimp only [sqQ4OutC16] at hS16_4
  have ⟨h16_01, h16_2a⟩ := spillsMatch_append_elim hS16_1; have ⟨h16_0, h16_1⟩ := spillsMatch_append_elim h16_01
  have ⟨h2a, h16_9a⟩ := spillsMatch_append_elim hOut16_2; have ⟨h2b, h16_6a⟩ := spillsMatch_append_elim h2a
  have ⟨h2c, h16_5⟩ := spillsMatch_append_elim h2b; have ⟨h2d, h16_4⟩ := spillsMatch_append_elim h2c
  have ⟨h16_2b, h16_3⟩ := spillsMatch_append_elim h2d
  have ⟨h3a, h16_9b⟩ := spillsMatch_append_elim hOut16_3; have ⟨h3b, h16_8⟩ := spillsMatch_append_elim h3a
  have ⟨h16_6b, h16_7⟩ := spillsMatch_append_elim h3b
  have ⟨h16_10, h16_11⟩ := spillsMatch_append_elim hS16_4
  have ⟨h8_2a, h8_5⟩ := cache8Match_append_elim hOut8_2; have ⟨h8_2b, h8_4⟩ := cache8Match_append_elim h8_2a
  have ⟨h8_1, h8_2⟩ := cache8Match_append_elim h8_2b
  have ⟨h8_6, h8_9⟩ := cache8Match_append_elim hOut8_3
  have ⟨h8_4a, h8_11⟩ := cache8Match_append_elim hOut8_4; have ⟨h8_4b, h8_10⟩ := cache8Match_append_elim h8_4a
  have ⟨h8_4c, h8_8⟩ := cache8Match_append_elim h8_4b; have ⟨h8_4d, h8_7⟩ := cache8Match_append_elim h8_4c
  have ⟨h8_0, h8_3⟩ := cache8Match_append_elim h8_4d
  have h16_0' := squeeze168C16_preserved hPres234 rfl h16_0
  have h16_1' := squeeze168C16_preserved hPres234 rfl h16_1
  have h16_2' : SpillsMatch st43 (squeeze168C16 21408 false L3) := by
    rw [← List.take_append_drop 4 (squeeze168C16 21408 false L3)]
    exact spillsMatch_append (squeeze168C16_slice_preserved hPres234 rfl h16_2a)
      (squeeze168C16_drop_preserved hPres34 rfl h16_2b)
  have h16_3' := squeeze168C16_preserved hPres34 rfl h16_3
  have h16_4' := squeeze168C16_preserved hPres34 rfl h16_4
  have h16_5' := squeeze168C16_preserved hPres34 rfl h16_5
  have h16_6' : SpillsMatch st43 (squeeze168C16 22080 false L1) := by
    rw [← List.take_append_drop 3 (squeeze168C16 22080 false L1)]
    exact spillsMatch_append (squeeze168C16_slice_preserved hPres34 rfl h16_6a)
      (squeeze168C16_drop_preserved hPres4 rfl h16_6b)
  have h16_7' := squeeze168C16_preserved hPres4 rfl h16_7
  have h16_8' := squeeze168C16_preserved hPres4 rfl h16_8
  have h16_9' : SpillsMatch st43 (squeeze168C16 22584 true L1) := by
    rw [← List.take_append_drop 1 (squeeze168C16 22584 true L1)]
    exact spillsMatch_append (squeeze168C16_slice_preserved hPres34 rfl h16_9a)
      (squeeze168C16_drop_preserved hPres4 rfl h16_9b)
  have h8_1' := squeeze168C8_preserved hPres34 rfl h8_1
  have h8_2' := squeeze168C8_preserved hPres34 rfl h8_2
  have h8_4' := squeeze168C8_preserved hPres34 rfl h8_4
  have h8_5' := squeeze168C8_preserved hPres34 rfl h8_5
  have h8_6' := squeeze168C8_preserved hPres4 rfl h8_6
  have h8_9' := squeeze168C8_preserved hPres4 rfl h8_9
  have hJoin3 : ∀ (base : Nat) (sA sB sC : KeccakState),
      (st43.drop base).take 168 = keccakExtractRate 21 sA →
      (st43.drop (base + 168)).take 168 = keccakExtractRate 21 sB →
      (st43.drop (base + 336)).take 168 = keccakExtractRate 21 sC →
      (st43.drop base).take 504 = keccakExtractRate 21 sA ++ keccakExtractRate 21 sB ++ keccakExtractRate 21 sC :=
    fun base sA sB sC h0 h1 h2 => by
      rw [show (504 : Nat) = 168 + (168 + 168) from rfl, List.take_add, List.drop_drop,
          List.take_add, List.drop_drop, Nat.add_assoc, h0, h1, h2, List.append_assoc]
  exact hCont st43 hL43 hPresAll hK3_43 hK5_43
    (hJoin3 21072 s0_1 s0_2 s0_3 (slice168_lo_of_squeeze168 h16_0' h8_0) (slice168_lo_of_squeeze168 h16_1' h8_1') (slice168_lo_of_squeeze168 h16_2' h8_2'))
    (hJoin3 21576 s1_1 s1_2 s1_3 (slice168_hi_of_squeeze168 h16_3' h8_3) (slice168_hi_of_squeeze168 h16_4' h8_4') (slice168_hi_of_squeeze168 h16_5' h8_5'))
    (hJoin3 22080 s2_1 s2_2 s2_3 (slice168_lo_of_squeeze168 h16_6' h8_6') (slice168_lo_of_squeeze168 h16_7' h8_7) (slice168_lo_of_squeeze168 h16_8' h8_8))
    (hJoin3 22584 s3_1 s3_2 s3_3 (slice168_hi_of_squeeze168 h16_9' h8_9') (slice168_hi_of_squeeze168 h16_10 h8_10) (slice168_hi_of_squeeze168 h16_11 h8_11))

/-! ## 5. Unified Rejection-Sampling Ladders (`b47 → b44` Rej1 & `b106 → b103` Rej2) via `MlKemV5RejKeccak` -/

private def kgRejInitEnv (nctx : Nat) : List MlKemV5RejKeccak.RVal :=
  (List.range nctx).map MlKemV5RejKeccak.RVal.pass ++
    [.pass nctx, .sampled, .slotPtr, .ldAddr 11, .pass (nctx + 1)]

private def kgRejExitEnv (nctx : Nat) : List MlKemV5RejKeccak.RVal :=
  kgRejInitEnv nctx ++ [.acc 0]

private def kgRejTopoOffs : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 20, 7, 21, 8, 22, 9, 23, 10, 24, 11, 25, 12, 26, 13, 27, 14, 28,
   15, 29, 16, 30, 17, 31, 18, 19, 32, 33]

private theorem checkRejLadder_rej1 :
    MlKemV5RejKeccak.checkRejLadderWith mlkemV5KyberKg_l1 47 44 (kgRejInitEnv 27) (kgRejExitEnv 27)
      (kgRejTopoOffs.map (· + 47)) = true := by rfl_kernel

private theorem checkRejLadder_rej2 :
    MlKemV5RejKeccak.checkRejLadderWith mlkemV5KyberKg_l1 106 103 (kgRejInitEnv 28) (kgRejExitEnv 28)
      (kgRejTopoOffs.map (· + 106)) = true := by rfl_kernel

private theorem kg_rejChunk_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base exitBid nctx : Nat} {topoBids : List BlockId}
    (hLadder : MlKemV5RejKeccak.checkRejLadderWith mlkemV5KyberKg_l1 base exitBid
      (kgRejInitEnv nctx) (kgRejExitEnv nctx) topoBids = true)
    {ctx : List Val} {laneVal remVal : Val}
    {dstOff bufOff sampled : Nat} {chunk : List (BitVec 8)}
    {stack : List (BitVec 8)} {hws : List (BitVec 16)}
    (hCtxLen : ctx.length = nctx)
    (hDst : dstOff + 544 ≤ 25440) (hBuf : bufOff + 24 ≤ 25440)
    (hBufDisj : kgDisjointRange bufOff 24 dstOff 544 = true)
    (_hChunkLen : chunk.length = 24) (hS : sampled < 256)
    (hHwsLen : hws.length = 272) (hLen : stack.length = 25440)
    (hBufEq : (stack.drop bufOff).take 24 = chunk)
    (hPack : (stack.drop dstOff).take 544 =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws)
    (hCont :
      ∀ stack',
        stack'.length = 25440 →
        (stack'.drop dstOff).take 544 =
          LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejWriteCandidates
              hws sampled (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk)) →
        (∀ lo n, kgDisjointRange lo n dstOff 544 = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop exitBid
          (ctx ++ [laneVal, .int .w64 (BitVec.ofNat 64 sampled),
            .int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)),
            remVal, .int .w64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length)])
          rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop base
      (ctx ++ [laneVal, .int .w64 (BitVec.ofNat 64 sampled),
        .int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)), remVal])
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  let passVals : List Val := ctx ++ [laneVal, remVal]
  have hPassRange : ∀ (sP cB : BitVec 64) (ch : List (BitVec 8)) (acc : Nat),
      ((List.range nctx).map MlKemV5RejKeccak.RVal.pass).map
        (MlKemV5RejKeccak.RVal.denote passVals sampled sP cB ch acc) = ctx := by
    intro sP cB ch acc
    apply List.ext_getElem (by simp [hCtxLen])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, MlKemV5RejKeccak.RVal.denote, passVals,
      List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2, Option.getD_some]
  have hPass0 : passVals.getD nctx (.int .w64 0#64) = laneVal := by
    simp [passVals, List.getD_eq_getElem?_getD, hCtxLen]
  have hPass1 : passVals.getD (nctx + 1) (.int .w64 0#64) = remVal := by
    simp [passVals, List.getD_eq_getElem?_getD, hCtxLen]
  have hBufAdd11 : ab 0 + BitVec.ofNat 64 bufOff + BitVec.ofNat 64 11 =
      ab 0 + BitVec.ofNat 64 (bufOff + 11) := MlKemV5SymEngine.bv64_add_ofNat_add (ab 0) bufOff 11
  have hDisj' : dstOff + 544 ≤ bufOff ∨ bufOff + 24 ≤ dstOff := by
    rw [kgDisjointRange, MlKemV5SymEngine.disjointRange_iff] at hBufDisj; omega
  have hRun := MlKemV5RejKeccak.bufReaches_rejLadderWith_flat_of_check
    (fn := mlkemV5KyberKg_l1) (symAddr := envCtx.symAddr) (ab := ab) (tls := cfg.tlsBase) (Stop := Stop)
    (passVals := passVals) (sampled := sampled) (stkBase := ab 0)
    (slotOff := dstOff) (rateOff := bufOff) (stkLen := 25440) (stkBs := stack) (stkIdx := 0)
    (rs := rs) (hws := hws) (m := BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx)
    hLadder hS hDst hBuf hDisj' hLen (by decide) hHwsLen hPack rfl
  have hInEq : (kgRejInitEnv nctx).map
      (MlKemV5RejKeccak.RVal.denote passVals sampled (ab 0 + BitVec.ofNat 64 dstOff)
        (ab 0 + BitVec.ofNat 64 bufOff) ((stack.drop bufOff).take 24) 0) =
      ctx ++ [laneVal, .int .w64 (BitVec.ofNat 64 sampled),
        .int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)), remVal] := by
    simp only [kgRejInitEnv, List.map_append, hPassRange, List.map_cons, List.map_nil,
      MlKemV5RejKeccak.RVal.denote, hPass0, hPass1, hBufAdd11]
  rw [← hInEq]
  refine hRun fun stack' hLen' hPack' hPresByte => ?_
  have hOutEq : (kgRejExitEnv nctx).map
      (MlKemV5RejKeccak.RVal.denote passVals sampled (ab 0 + BitVec.ofNat 64 dstOff)
        (ab 0 + BitVec.ofNat 64 bufOff) ((stack.drop bufOff).take 24)
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24
          ((stack.drop bufOff).take 24)).length) =
      ctx ++ [laneVal, .int .w64 (BitVec.ofNat 64 sampled),
        .int .w64 (ab 0 + BitVec.ofNat 64 dstOff), .int .w64 (ab 0 + BitVec.ofNat 64 (bufOff + 11)),
        remVal, .int .w64 (BitVec.ofNat 64
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length)] := by
    simp only [kgRejExitEnv, kgRejInitEnv, List.map_append, hPassRange, List.map_cons, List.map_nil,
      MlKemV5RejKeccak.RVal.denote, hPass0, hPass1, hBufAdd11, hBufEq, Nat.add_zero, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [hOutEq]
  rw [hBufEq] at hPack'
  exact hCont stack' hLen' hPack' fun lo n hD =>
    MlKemV5SymEngine.list_slice_eq_of_getElem? fun j hjLo hjHi =>
      hPresByte j (by rw [kgDisjointRange, MlKemV5SymEngine.disjointRange_iff] at hD; omega)

/-! ## 5B. Unified Rej1 (`b43..b46..b42 → b81`) & Rej2 (`b102..b105..b101 → b140`) Loops -/

private theorem bufCell_read_w64 {ab0 w : BitVec 64} {off : Nat} {stack : List (BitVec 8)}
    (hLen : stack.length = 25440) (hFit : off + 8 ≤ 25440)
    (hEq : (stack.drop off).take 8 = Arm64.leBytes64 w) :
    (BufCell.init ab0 .full stack).read (ab0 + BitVec.ofNat 64 off) .w64 = some (.int .w64 w) := by
  have hSub : ab0 + BitVec.ofNat 64 off - ab0 = BitVec.ofNat 64 off := by bv_solve
  have hOff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [BufCell.read, MemW.bytes, hSub, hOff, hLen, hFit, show (25440 : Nat) ≤ 2 ^ 64 by decide,
    and_self, ite_true, hEq, ← encodeLE_w64_eq_leBytes64]
  exact congrArg some (Val.decodeLE_encodeLE .w64 rfl)

private theorem bufCell_write_w64 {ab0 w : BitVec 64} {off : Nat} {stack : List (BitVec 8)}
    (hLen : stack.length = 25440) (hFit : off + 8 ≤ 25440) :
    (BufCell.init ab0 .full stack).write (ab0 + BitVec.ofNat 64 off) .w64 (.int .w64 w) =
      some [BufCell.init ab0 .full (updateBytes stack off (Val.encodeLE .w64 (.int .w64 w)))] := by
  have hSub : ab0 + BitVec.ofNat 64 off - ab0 = BitVec.ofNat 64 off := by bv_solve
  have hOff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [BufCell.write, MemW.bytes, hSub, hOff, hLen, hFit, show (25440 : Nat) ≤ 2 ^ 64 by decide,
    and_self, ite_true, updateBytes, updateBytes]

private theorem envGetList_ctx_rev (pref ctx : List Val) :
    envGetList (pref ++ ctx.reverse) ((List.range ctx.length).reverse.map (· + pref.length)) = ctx := by
  have hAux : ∀ (k : Nat) (_hk : k ≤ ctx.length),
      envGetList (pref ++ ctx.reverse) ((List.range k).reverse.map (· + pref.length)) =
        ctx.drop (ctx.length - k) := by
    intro k
    induction k with
    | zero => intro _; simp [envGetList]
    | succ k' ih =>
        intro hk
        rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.map_append, List.map_cons, List.map_nil, List.singleton_append]
        have hTail := ih (by omega)
        simp only [envGetList, List.map_cons] at hTail ⊢
        rw [hTail]
        have hGet : envGet (pref ++ ctx.reverse) (k' + pref.length) = envGet ctx.reverse k' := by
          simp only [envGet, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : pref.length ≤ k' + pref.length),
            show k' + pref.length - pref.length = k' by omega]
        rw [hGet]
        have hIdx : ctx.length - (k' + 1) < ctx.length := by omega
        have hDrop : ctx.drop (ctx.length - (k' + 1)) =
            ctx[ctx.length - (k' + 1)]'hIdx :: ctx.drop (ctx.length - k') := by
          rw [List.drop_eq_getElem_cons hIdx]; congr 2; omega
        rw [hDrop]; congr 1
        simp only [envGet, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega : k' < ctx.reverse.length),
          Option.getD_some, List.getElem_reverse]
        congr 1; omega
  simpa using hAux ctx.length (Nat.le_refl _)

private def kgRejHdrOps : List Op :=
  [ Op.pure (.const .w64 256#64) [], Op.pure (.bin .sub .w64) [4, 0],
    Op.pure (.const .w64 0#64) [], Op.pure (.cmp .slt .w64) [1, 0],
    Op.pure (.cmp .eq .w64) [2, 1], Op.pure (.cmp .uge .w64) [8, 4],
    Op.pure (.ovf .subS .w64) [9, 5] ]

private def kgRejAddOps : List Op :=
  [ Op.pure (.bin .add .w64) [0, 4] ]

private def kgRejStepOps : List Op :=
  [ Op.pure (.const .w64 1#64) [], Op.pure (.bin .sub .w64) [1, 0],
    Op.pure (.const .w64 0#64) [], Op.pure (.cmp .slt .w64) [1, 0],
    Op.pure (.cmp .eq .w64) [2, 1], Op.pure (.cmp .uge .w64) [5, 4],
    Op.pure (.ovf .subS .w64) [6, 5], Op.pure (.const .w64 24#64) [],
    Op.pure (.bin .add .w64) [9, 0] ]

private theorem kg_rejChunkLoop_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {nctx bHdr bAdd bStep bDone bLadder : Nat} {topoBids : List BlockId}
    (hHdrSome : (mlkemV5KyberKg_l1.blocks[bHdr]?).isSome = true)
    (hAddSome : (mlkemV5KyberKg_l1.blocks[bAdd]?).isSome = true)
    (hStepSome : (mlkemV5KyberKg_l1.blocks[bStep]?).isSome = true)
    (hHdrOps : (kgBlk bHdr).ops = kgRejHdrOps)
    (hHdrTerm : (kgBlk bHdr).term = Term.condBr 1 bStep
      (((List.range nctx).reverse.map (· + 12)) ++ [11, 10, 9, 8, 7])
      bLadder (((List.range nctx).reverse.map (· + 12)) ++ [11, 10, 9, 8, 7]))
    (hAddOps : (kgBlk bAdd).ops = kgRejAddOps)
    (hAddTerm : (kgBlk bAdd).term = Term.br bStep
      (((List.range nctx).reverse.map (· + 7)) ++ [6, 0, 4, 3, 2]))
    (hStepOps : (kgBlk bStep).ops = kgRejStepOps)
    (hStepTerm : (kgBlk bStep).term = Term.condBr 4 bDone
      (((List.range nctx).reverse.map (· + 14)) ++ [13, 12])
      bHdr (((List.range nctx).reverse.map (· + 14)) ++ [13, 12, 11, 0, 7]))
    (hLadder : MlKemV5RejKeccak.checkRejLadderWith mlkemV5KyberKg_l1 bLadder bAdd
      (kgRejInitEnv nctx) (kgRejExitEnv nctx) topoBids = true)
    {ctx : List Val} {laneVal : Val} {dstOff baseBuf total : Nat}
    {buf : List (BitVec 8)}
    (hCtxLen : ctx.length = nctx)
    (hDst : dstOff + 544 ≤ 25440) (hBaseBuf : baseBuf + 24 * total ≤ 25440)
    (hBufDisj : kgDisjointRange baseBuf (24 * total) dstOff 544 = true)
    (hBufLen : buf.length = 24 * total) :
    ∀ (rem idx : Nat) (_hSum : idx + rem = total) (_hRemPos : 0 < rem)
      (cands : List Nat) (sampled : Nat) (hws : List (BitVec 16)) (stack : List (BitVec 8)),
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv cands sampled hws →
      stack.length = 25440 →
      (stack.drop baseBuf).take (24 * total) = buf →
      (stack.drop dstOff).take 544 =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws →
      (∀ (sampled' : Nat) (hws' : List (BitVec 16)) (stack' : List (BitVec 8)),
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv
          (cands ++ ((List.range rem).map fun j =>
            LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24
              ((buf.drop (24 * (idx + j))).take 24)).flatten)
          sampled' hws' →
        stack'.length = 25440 →
        (stack'.drop dstOff).take 544 =
          LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws' →
        (∀ lo n, kgDisjointRange lo n dstOff 544 = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bDone
          (ctx ++ [laneVal, .int .w64 (BitVec.ofNat 64 sampled')])
          rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bHdr
        (ctx ++ [laneVal, .int .w64 (BitVec.ofNat 64 sampled),
          .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
          .int .w64 (ab 0 + BitVec.ofNat 64 (baseBuf + 24 * idx + 11)),
          .int .w64 (BitVec.ofNat 64 rem)])
        rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem
  | 0, _, _, hRemPos, _, _, _, _, _, _, _, _, _ => absurd hRemPos (Nat.lt_irrefl 0)
  | rem' + 1, idx, hSum, _, cands, sampled, hws, stack, hRaw, hLen, hBufEq, hPack, hCont => by
      have hHwsLen : hws.length = 272 := hRaw.1
      have hSampledLe : sampled ≤ 271 := by rcases hRaw.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      let chunk := (buf.drop (24 * idx)).take 24
      have hChunkLen : chunk.length = 24 := by
        simp [chunk, List.length_take, List.length_drop, hBufLen]; omega
      have hChunkEq : (stack.drop (baseBuf + 24 * idx)).take 24 = chunk := by
        have hD := MlKemV5SymEngine.slice_of_slice (bs := stack) (o1 := baseBuf) (l1 := 24 * total)
          (o2 := 24 * idx) (l2 := 24) (by omega)
        rw [← hD, hBufEq]
      have hStepBlk : ∀ (sampled1 : Nat) (hws1 : List (BitVec 16)) (stack1 : List (BitVec 8)),
          LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv
            (cands ++ LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk)
            sampled1 hws1 →
          stack1.length = 25440 →
          (stack1.drop dstOff).take 544 =
            LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1 →
          (∀ lo n, kgDisjointRange lo n dstOff 544 = true → (stack1.drop lo).take n = (stack.drop lo).take n) →
          BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bStep
            (ctx ++ [laneVal, .int .w64 (BitVec.ofNat 64 sampled1),
              .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
              .int .w64 (ab 0 + BitVec.ofNat 64 (baseBuf + 24 * idx + 11)),
              .int .w64 (BitVec.ofNat 64 (rem' + 1))])
            rs (BufCell.init (ab 0) .full stack1 :: kgRoBufCells envCtx) arm64BufRawSem := by
        intro sampled1 hws1 stack1 hRaw1 hLen1 hPack1 hDisj1
        refine BufReachesAux.stepMid bStep _ rs (BufCell.init (ab 0) .full stack1 :: kgRoBufCells envCtx)
          (fun out m' => ∃ nb nvs, out = .jump nb nvs rs ∧
            BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop nb nvs rs m' arm64BufRawSem)
          ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h)
          (fun nb nvs nrs m' ⟨nb', nvs', hJ, hR⟩ => by cases hJ; exact hR)
        rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 Mem2RegPlan.empty envCtx.symAddr ab cfg.tlsBase bStep (kgBlk_getElem? bStep hStepSome),
            promoteBlock_ops_empty Mem2RegPlan.empty bStep _ rfl rfl, hStepOps, hStepTerm]
        rw [show (ctx ++ [laneVal, .int .w64 (BitVec.ofNat 64 sampled1),
            .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
            .int .w64 (ab 0 + BitVec.ofNat 64 (baseBuf + 24 * idx + 11)),
            .int .w64 (BitVec.ofNat 64 (rem' + 1))]).reverse =
            [.int .w64 (BitVec.ofNat 64 (rem' + 1)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (baseBuf + 24 * idx + 11)),
             .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
             .int .w64 (BitVec.ofNat 64 sampled1), laneVal] ++ ctx.reverse by simp [List.reverse_append]]
        simp only [kgRejStepOps, List.map_cons, List.map_nil, evalPromotedOps,
          evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, dite_true, envGet, envGetList, List.cons_append, List.nil_append]
        dsimp only [evalPromotedTerm]
        simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, Val.asBool]
        have hSubRem : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
          apply BitVec.eq_of_toNat_eq
          have hR : rem' < 25440 := by omega
          simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        rw [hSubRem]
        have hPref14 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Val),
            envGetList (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: ctx.reverse)
              ((List.range nctx).reverse.map (· + 14)) = ctx := by
          intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
          rw [← hCtxLen]
          exact envGetList_ctx_rev [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] ctx
        cases rem' with
        | zero =>
            simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ite_true]
            refine BufFuncMReaches.ret ⟨bDone, _, rfl, ?_⟩
            dsimp only [envGetList]; rw [List.map_append]
            change BufReaches _ _ _ _ _ _ (envGetList _ _ ++ envGetList _ _) _ _ _
            rw [hPref14]
            simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD_eq_getElem?_getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            have hFlat1 : ((List.range 1).map fun j =>
                LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24
                  ((buf.drop (24 * (idx + j))).take 24)).flatten =
                LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk := by
              simp [chunk]
            rw [← hFlat1] at hRaw1
            exact hCont sampled1 hws1 stack1 hRaw1 hLen1 hPack1 hDisj1
        | succ rem'' =>
            have hNe0 : (BitVec.ofNat 64 (rem'' + 1) == 0#64) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; have hN := congrArg BitVec.toNat h
              have hR : rem'' + 1 < 25440 := by omega
              simp [BitVec.toNat_ofNat] at hN; omega
            simp only [hNe0, Bool.false_eq_true, ite_false]
            refine BufFuncMReaches.ret ⟨bHdr, _, rfl, ?_⟩
            dsimp only [envGetList]; rw [List.map_append]
            change BufReaches _ _ _ _ _ _ (envGetList _ _ ++ envGetList _ _) _ _ _
            rw [hPref14]
            simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD_eq_getElem?_getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            have hBufAdd : ab 0 + BitVec.ofNat 64 (baseBuf + 24 * idx + 11) + 24#64 =
                ab 0 + BitVec.ofNat 64 (baseBuf + 24 * (idx + 1) + 11) := by
              rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, MlKemV5SymEngine.bv64_add_ofNat_add,
                  show baseBuf + 24 * idx + 11 + 24 = baseBuf + 24 * (idx + 1) + 11 by omega]
            rw [hBufAdd]
            refine kg_rejChunkLoop_bufReaches hHdrSome hAddSome hStepSome hHdrOps hHdrTerm hAddOps hAddTerm
              hStepOps hStepTerm hLadder hCtxLen hDst hBaseBuf hBufDisj hBufLen
              (rem'' + 1) (idx + 1) (by omega) (by omega)
              (cands ++ LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk)
              sampled1 hws1 stack1 hRaw1 hLen1 ((hDisj1 baseBuf (24 * total) hBufDisj).trans hBufEq) hPack1 ?_
            intro sampled2 hws2 stack2 hRaw2 hLen2 hPack2 hDisj2
            have hRangeShift :
                ((List.range (rem'' + 2)).map fun j =>
                  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24
                    ((buf.drop (24 * (idx + j))).take 24)).flatten =
                LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk ++
                ((List.range (rem'' + 1)).map fun j =>
                  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24
                    ((buf.drop (24 * (idx + 1 + j))).take 24)).flatten := by
              rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
              simp only [Nat.add_zero, chunk, Function.comp_def]
              congr 1; apply congrArg List.flatten; apply List.map_congr_left; intro j _
              rw [show idx + 1 + j = idx + (j + 1) by omega]
            rw [List.append_assoc, ← hRangeShift] at hRaw2
            exact hCont sampled2 hws2 stack2 hRaw2 hLen2 hPack2
              (fun lo n hD => (hDisj2 lo n hD).trans (hDisj1 lo n hD))
      -- Step bHdr
      refine BufReachesAux.stepMid bHdr _ rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx)
        (fun out m' => ∃ nb nvs, out = .jump nb nvs rs ∧
          BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop nb nvs rs m' arm64BufRawSem)
        ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h)
        (fun nb nvs nrs m' ⟨nb', nvs', hJ, hR⟩ => by cases hJ; exact hR)
      rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 Mem2RegPlan.empty envCtx.symAddr ab cfg.tlsBase bHdr (kgBlk_getElem? bHdr hHdrSome),
          promoteBlock_ops_empty Mem2RegPlan.empty bHdr _ rfl rfl, hHdrOps, hHdrTerm]
      rw [show (ctx ++ [laneVal, .int .w64 (BitVec.ofNat 64 sampled),
          .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
          .int .w64 (ab 0 + BitVec.ofNat 64 (baseBuf + 24 * idx + 11)),
          .int .w64 (BitVec.ofNat 64 (rem' + 1))]).reverse =
          [.int .w64 (BitVec.ofNat 64 (rem' + 1)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (baseBuf + 24 * idx + 11)),
           .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
           .int .w64 (BitVec.ofNat 64 sampled), laneVal] ++ ctx.reverse by simp [List.reverse_append]]
      simp only [kgRejHdrOps, List.map_cons, List.map_nil, evalPromotedOps,
        evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, dite_true, envGet, envGetList, List.cons_append, List.nil_append]
      dsimp only [evalPromotedTerm]
      simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, Val.asBool]
      have hPref12 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Val),
          envGetList (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: ctx.reverse)
            ((List.range nctx).reverse.map (· + 12)) = ctx := by
        intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
        rw [← hCtxLen]
        exact envGetList_ctx_rev [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] ctx
      have hStepPure := hRaw.step_chunk24 chunk
      by_cases hLt : sampled < 256
      · simp only [show (256#64).ule (BitVec.ofNat 64 sampled) = false by
            simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega,
          Bool.false_eq_true, ite_false]
        refine BufFuncMReaches.ret ⟨bLadder, _, rfl, ?_⟩
        dsimp only [envGetList]; rw [List.map_append]
        change BufReaches _ _ _ _ _ _ (envGetList _ _ ++ envGetList _ _) _ _ _
        rw [hPref12]
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have hChunkDisj : kgDisjointRange (baseBuf + 24 * idx) 24 dstOff 544 = true := by
          rw [kgDisjointRange, MlKemV5SymEngine.disjointRange_iff] at hBufDisj ⊢; omega
        refine kg_rejChunk_bufReaches hLadder hCtxLen hDst (by omega) hChunkDisj hChunkLen hLt hHwsLen hLen hChunkEq hPack ?_
        intro stack1 hLen1 hPack1 hDisj1
        refine BufReachesAux.stepMid bAdd _ rs (BufCell.init (ab 0) .full stack1 :: kgRoBufCells envCtx)
          (fun out m' => ∃ nb nvs, out = .jump nb nvs rs ∧
            BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop nb nvs rs m' arm64BufRawSem)
          ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h)
          (fun nb nvs nrs m' ⟨nb', nvs', hJ, hR⟩ => by cases hJ; exact hR)
        rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 Mem2RegPlan.empty envCtx.symAddr ab cfg.tlsBase bAdd (kgBlk_getElem? bAdd hAddSome),
            promoteBlock_ops_empty Mem2RegPlan.empty bAdd _ rfl rfl, hAddOps, hAddTerm]
        rw [show (ctx ++ [laneVal, .int .w64 (BitVec.ofNat 64 sampled),
            .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
            .int .w64 (ab 0 + BitVec.ofNat 64 (baseBuf + 24 * idx + 11)),
            .int .w64 (BitVec.ofNat 64 (rem' + 1)),
            .int .w64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length)]).reverse =
            [.int .w64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length),
             .int .w64 (BitVec.ofNat 64 (rem' + 1)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (baseBuf + 24 * idx + 11)),
             .int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
             .int .w64 (BitVec.ofNat 64 sampled), laneVal] ++ ctx.reverse by simp [List.reverse_append]]
        simp only [kgRejAddOps, List.map_cons, List.map_nil, evalPromotedOps,
          evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true,
          envGet, envGetList, List.cons_append, List.nil_append]
        dsimp only [evalPromotedTerm]
        refine BufFuncMReaches.ret ⟨bStep, _, rfl, ?_⟩
        dsimp only [envGetList]; rw [List.map_append]
        change BufReaches _ _ _ _ _ _ (envGetList _ _ ++ envGetList _ _) _ _ _
        have hPref7 : ∀ (a0 a1 a2 a3 a4 a5 a6 : Val),
            envGetList (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: ctx.reverse)
              ((List.range nctx).reverse.map (· + 7)) = ctx := by
          intro a0 a1 a2 a3 a4 a5 a6
          rw [← hCtxLen]
          exact envGetList_ctx_rev [a0, a1, a2, a3, a4, a5, a6] ctx
        rw [hPref7]
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          show BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length +
              BitVec.ofNat 64 sampled =
            BitVec.ofNat 64 (sampled + (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24 chunk).length) by
            rw [← BitVec.ofNat_add, Nat.add_comm]]
        simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejChunkStepPure, hLt, ite_true] at hStepPure
        exact hStepBlk _ _ stack1 hStepPure hLen1 hPack1 hDisj1
      · simp only [show (256#64).ule (BitVec.ofNat 64 sampled) = true by
            simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]; omega, ite_true]
        refine BufFuncMReaches.ret ⟨bStep, _, rfl, ?_⟩
        dsimp only [envGetList]; rw [List.map_append]
        change BufReaches _ _ _ _ _ _ (envGetList _ _ ++ envGetList _ _) _ _ _
        rw [hPref12]
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejChunkStepPure, hLt, ite_false] at hStepPure
        exact hStepBlk sampled hws stack hStepPure hLen hPack (fun _ _ _ => rfl)

private def b43LaneSArgs (c : BitVec 64) (L3 L5 : Nat → BitVec 128) (lane : Nat) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .val (.int .w64 (BitVec.ofNat 64 lane)), .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .val (.v128 (L3 22)), .ptr 0 (21072 + 504 * lane + 11),
    .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64), .val (.v128 (L3 0)),
    .val (.int .w64 c), .val (.v128 (L3 1)), .val (.v128 (L3 2)), .val (.v128 (L3 17)),
    .val (.v128 (L3 16)), .val (.v128 (L5 20)), .val (.v128 (L3 12)), .val (.v128 (L3 18)),
    .val (.v128 (L5 6)), .val (.v128 (L5 12)), .val (.v128 (L5 19)), .val (.v128 (L3 20)),
    .val (.v128 (L5 13)) ]

private def b81EntrySArgs (c : BitVec 64) (L3 L5 : Nat → BitVec 128) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .val (.v128 (L3 22)),
    .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64), .val (.v128 (L3 0)),
    .val (.int .w64 c), .val (.v128 (L3 1)), .val (.v128 (L3 2)), .val (.v128 (L3 17)),
    .val (.v128 (L3 16)), .val (.v128 (L5 20)), .val (.v128 (L3 12)), .val (.v128 (L3 18)),
    .val (.v128 (L5 6)), .val (.v128 (L5 12)), .val (.v128 (L5 19)), .val (.v128 (L3 20)),
    .val (.v128 (L5 13)) ]

private def b102LaneSArgs (c : BitVec 64) (L7 : Nat → BitVec 128) (lane : Nat) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .ptr 0 (23504 + 168 * lane + 11), .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64),
    .val (.v128 (L7 15)), .val (.int .w64 c), .val (.v128 (L7 14)), .val (.v128 (L7 23)),
    .val (.v128 (L7 18)), .val (.v128 (L7 20)), .val (.v128 (L7 19)), .val (.v128 (L7 21)),
    .val (.v128 (L7 16)), .val (.v128 (L7 11)), .val (.v128 (L7 6)), .val (.v128 (L7 24)),
    .val (.v128 (L7 12)), .val (.v128 (L7 8)), .val (.v128 (L7 0)), .val (.v128 (L7 13)),
    .val (.int .w64 (BitVec.ofNat 64 lane)) ]

private def b140EntrySArgs (c : BitVec 64) (L7 : Nat → BitVec 128) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64),
    .val (.v128 (L7 15)), .val (.int .w64 c), .val (.v128 (L7 14)), .val (.v128 (L7 23)),
    .val (.v128 (L7 18)), .val (.v128 (L7 20)), .val (.v128 (L7 19)), .val (.v128 (L7 21)),
    .val (.v128 (L7 16)), .val (.v128 (L7 11)), .val (.v128 (L7 6)), .val (.v128 (L7 24)),
    .val (.v128 (L7 12)), .val (.v128 (L7 8)), .val (.v128 (L7 0)), .val (.v128 (L7 13)) ]

private theorem kg_rejLane_cnt_write_props {stack stack1 : List (BitVec 8)} {lane sampled1 : Nat}
    {hws1 : List (BitVec 16)}
    (hLane : lane < 4) (hLen1 : stack1.length = 25440)
    (hPack1 : (stack1.drop (2384 + 544 * lane)).take 544 =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1)
    (hDisj1 : ∀ lo n, kgDisjointRange lo n (2384 + 544 * lane) 544 = true →
      (stack1.drop lo).take n = (stack.drop lo).take n) :
    let st2 := updateBytes stack1 (25040 + 8 * lane)
      (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 sampled1)))
    st2.length = 25440 ∧
    (st2.drop (2384 + 544 * lane)).take 544 =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1 ∧
    (st2.drop (25040 + 8 * lane)).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 sampled1) ∧
    (∀ lo n, kgDisjointRange lo n (2384 + 544 * lane) 544 = true →
      kgDisjointRange lo n (25040 + 8 * lane) 8 = true →
      (st2.drop lo).take n = (stack.drop lo).take n) := by
  have hEnc := encodeLE_w64_eq_leBytes64 (BitVec.ofNat 64 sampled1)
  have hELen : (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 sampled1))).length = 8 := by rw [hEnc]; simp [Arm64.leBytes64]
  have hEnd : (25040 + 8 * lane) + (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 sampled1))).length ≤ stack1.length := by omega
  refine ⟨by rw [MlKemV5SymEngine.updateBytes_length hEnd, hLen1], ?_, ?_, ?_⟩
  · rw [MlKemV5SymEngine.updateBytes_slice_disjoint hEnd (by omega)]; exact hPack1
  · simpa [hELen, hEnc] using MlKemV5SymEngine.updateBytes_slice_eq hEnd
  · intro lo n hD1 hD2
    rw [kgDisjointRange, MlKemV5SymEngine.disjointRange_iff] at hD2
    rw [MlKemV5SymEngine.updateBytes_slice_disjoint hEnd (by omega)]
    exact hDisj1 lo n hD1

private theorem kg_rejLane_cands_eq {buf : List (BitVec 8)} {total : Nat} (hBufLen : buf.length = 24 * total) :
    ((List.range total).map fun j =>
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Chunk24
        ((buf.drop (24 * (0 + j))).take 24)).flatten = parseRej12Candidates buf := by
  have hTake := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_take_chunks buf total (by omega)
  rw [List.take_of_length_le (by omega : buf.length ≤ 24 * total)] at hTake
  simpa [Nat.zero_add] using hTake.symm

private theorem kg_rejLane_addr_helpers (ab0 : BitVec 64) {lane : Nat} (hLane : lane < 4) (base step : Nat) :
    ab0 + 25040#64 + (BitVec.ofNat 64 lane <<< ((3#64).toNat % W.w64.bits)) = ab0 + BitVec.ofNat 64 (25040 + 8 * lane) ∧
    ab0 + 2384#64 + BitVec.ofNat 64 lane * 544#64 = ab0 + BitVec.ofNat 64 (2384 + 544 * lane) ∧
    BitVec.ofNat 64 lane + 1#64 = BitVec.ofNat 64 (lane + 1) ∧
    ab0 + BitVec.ofNat 64 (base + step * lane + 11) + BitVec.ofNat 64 step =
      ab0 + BitVec.ofNat 64 (base + step * (lane + 1) + 11) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc]; congr 1
    rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl <;> decide
  · rw [BitVec.add_assoc]; congr 1
    rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl <;> decide
  · rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  · rw [MlKemV5SymEngine.bv64_add_ofNat_add, show base + step * lane + 11 + step = base + step * (lane + 1) + 11 by rw [Nat.mul_succ]; omega]

private theorem rej1_lane_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (L3 L5 : Nat → BitVec 128) (lane : Nat) (hLane : lane < 4)
    {cands : List Nat} {sampled : Nat} {hws : List (BitVec 16)}
    {buf stack : List (BitVec 8)}
    (hRaw : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv cands sampled hws)
    (hBufLen : buf.length = 504) (hLen : stack.length = 25440)
    (hCntEq : (stack.drop (25040 + 8 * lane)).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 sampled))
    (hBufEq : (stack.drop (21072 + 504 * lane)).take 504 = buf)
    (hPack : (stack.drop (2384 + 544 * lane)).take 544 =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws)
    (hCont : ∀ (sampled' : Nat) (hws' : List (BitVec 16)) (stack' : List (BitVec 8)),
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv
        (cands ++ parseRej12Candidates buf) sampled' hws' →
      stack'.length = 25440 →
      (stack'.drop (2384 + 544 * lane)).take 544 =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws' →
      (stack'.drop (25040 + 8 * lane)).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 sampled') →
      (∀ lo n, kgDisjointRange lo n (2384 + 544 * lane) 544 = true →
        kgDisjointRange lo n (25040 + 8 * lane) 8 = true →
        (stack'.drop lo).take n = (stack.drop lo).take n) →
      if lane + 1 = 4 then
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 81
          ((b81EntrySArgs c L3 L5).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
          rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 43
          ((b43LaneSArgs c L3 L5 (lane + 1)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
          rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 43
      ((b43LaneSArgs c L3 L5 lane).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  have ⟨hCntAddr, hDstAddr, hLaneAdd, hBufNext504⟩ := kg_rejLane_addr_helpers (ab 0) hLane 21072 504
  have h43Ops : (kgBlk 43).ops = [ Op.pure (.bin .mul .w64) [25, 16], Op.pure (.bin .add .w64) [25, 0],
      Op.pure (.const .w64 3#64) [], Op.pure (.bin .shl .w64) [28, 0], Op.pure (.bin .add .w64) [26, 0],
      Op.load .w64 0, Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 32],
      Op.pure (.const .w64 1#64) [], Op.pure (.bin .add .w64) [34, 0], Op.pure (.const .w64 0#64) [],
      Op.pure (.bin .or .w64) [0, 28], Op.pure (.const .w32 21#32) [], Op.pure (.zext .w32 .w64) [0] ] := rfl
  have h43Term : (kgBlk 43).term = Term.br 46 [40, 4, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 6, 8, 12, 2, 0] := rfl
  have h42Ops : (kgBlk 42).ops = [ Op.pure (.const .w64 4#64) [], Op.pure (.bin .sub .w64) [28, 0],
      Op.pure (.const .w64 0#64) [], Op.pure (.cmp .slt .w64) [1, 0], Op.pure (.cmp .eq .w64) [2, 1],
      Op.pure (.cmp .uge .w64) [32, 4], Op.pure (.ovf .subS .w64) [33, 5], Op.pure (.const .w64 504#64) [],
      Op.pure (.bin .add .w64) [27, 0], Op.pure (.const .w64 3#64) [], Op.pure (.bin .shl .w64) [11, 0],
      Op.pure (.bin .add .w64) [35, 0], Op.store .w64 0 12 ] := rfl
  have h42Term : (kgBlk 42).term = Term.condBr 7 81 [40, 38, 37, 36, 35, 34, 33, 32, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14]
      43 [40, 39, 38, 37, 36, 35, 34, 33, 32, 3, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14] := rfl
  refine BufReachesAux.stepMid 43 _ rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx)
    (fun out m' => ∃ nb nvs, out = .jump nb nvs rs ∧
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop nb nvs rs m' arm64BufRawSem)
    ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h) (fun nb nvs nrs m' ⟨nb', nvs', hJ, hR⟩ => by cases hJ; exact hR)
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 Mem2RegPlan.empty envCtx.symAddr ab cfg.tlsBase 43 (kgBlk_getElem? 43 rfl),
      promoteBlock_ops_empty Mem2RegPlan.empty 43 _ rfl rfl, h43Ops, h43Term]
  simp only [b43LaneSArgs, List.map_cons, List.map_nil, ExtVal.eval, kgBasesFn,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    evalPromotedOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, dite_true, envGet, envGetList]
  rw [hCntAddr]
  refine BufFuncMReaches.load_at (idx := 0) rfl (bufCell_read_w64 hLen (by omega) hCntEq) ?_
  simp only [evalPromotedTerm, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    envGet, envGetList, List.map_cons, List.map_nil]
  refine BufFuncMReaches.ret ⟨46, _, rfl, ?_⟩
  rw [hDstAddr, BitVec.zero_or, hLaneAdd, BitVec.zero_or, show BitVec.zeroExtend W.w64.bits 21#32 = 21#64 from rfl]
  let ctx46 : List Val :=
    [ .int .w64 (c + 1#64), .int .w64 (BitVec.ofNat 64 (lane + 1)),
      .int .w64 (ab 0 + 2384#64), .int .w64 (envCtx.symAddr 4), .int .w64 (ab 0 + 25040#64),
      .int .w64 (ab 0 + 23504#64), .int .w64 (ab 0 + 23768#64), .int .w64 (ab 0 + 25504#64),
      .v128 (L3 22), .int .w64 (ab 0 + BitVec.ofNat 64 (21072 + 504 * lane + 11)),
      .int .w64 544#64, .int .w64 (ab 0 + 23515#64), .int .w64 256#64, .v128 (L3 0),
      .int .w64 c, .v128 (L3 1), .v128 (L3 2), .v128 (L3 17), .v128 (L3 16), .v128 (L5 20),
      .v128 (L3 12), .v128 (L3 18), .v128 (L5 6), .v128 (L5 12), .v128 (L5 19), .v128 (L3 20), .v128 (L5 13) ]
  have hLoop := kg_rejChunkLoop_bufReaches (envCtx := envCtx) (cfg := cfg) (ab := ab) (Stop := Stop) (rs := rs)
    (nctx := 27) (bHdr := 46) (bAdd := 44) (bStep := 45) (bDone := 42) (bLadder := 47)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl checkRejLadder_rej1
    (ctx := ctx46) (laneVal := .int .w64 (BitVec.ofNat 64 lane))
    (dstOff := 2384 + 544 * lane) (baseBuf := 21072 + 504 * lane) (total := 21) (buf := buf)
    rfl (by omega) (by omega) ((MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega)) (by omega)
    21 0 rfl (by decide) cands sampled hws stack hRaw hLen (by simpa using hBufEq) hPack
  simp only [Nat.mul_zero, Nat.add_zero] at hLoop
  refine hLoop ?_
  intro sampled1 hws1 stack1 hRaw1 hLen1 hPack1 hDisj1
  refine BufReachesAux.stepMid 42 _ rs (BufCell.init (ab 0) .full stack1 :: kgRoBufCells envCtx)
    (fun out m' => ∃ nb nvs, out = .jump nb nvs rs ∧
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop nb nvs rs m' arm64BufRawSem)
    ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h) (fun nb nvs nrs m' ⟨nb', nvs', hJ, hR⟩ => by cases hJ; exact hR)
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 Mem2RegPlan.empty envCtx.symAddr ab cfg.tlsBase 42 (kgBlk_getElem? 42 rfl),
      promoteBlock_ops_empty Mem2RegPlan.empty 42 _ rfl rfl, h42Ops, h42Term]
  simp only [ctx46, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
    List.map_cons, List.map_nil, evalPromotedOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
    Val.asInt, Val.as64, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, dite_true, envGet, envGetList]
  rw [hCntAddr]
  refine BufFuncMReaches.store_at (idx := 0) rfl (bufCell_write_w64 hLen1 (by omega)) ?_
  simp only [evalPromotedTerm, Val.asBool, envGet, envGetList, List.map_cons, List.map_nil,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have ⟨hLen2, hPack2, hCnt2, hDisjAll⟩ := kg_rejLane_cnt_write_props hLane hLen1 hPack1 hDisj1 (sampled1 := sampled1)
  rw [kg_rejLane_cands_eq (total := 21) (by omega)] at hRaw1
  have hPost := hCont sampled1 hws1 _ hRaw1 hLen2 hPack2 hCnt2 hDisjAll
  by_cases hDone : lane + 1 = 4
  · simp only [show (BitVec.ofNat 64 (lane + 1) - 4#64 == 0#64) = true by rw [hDone]; rfl, ite_true]
    simp only [hDone, ite_true] at hPost
    exact BufFuncMReaches.ret ⟨81, _, rfl, hPost⟩
  · have hNe4 : (BitVec.ofNat 64 (lane + 1) - 4#64 == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have hN := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hN; omega
    simp only [hNe4, Bool.false_eq_true, ite_false]
    simp only [hDone, ite_false, b43LaneSArgs, List.map_cons, List.map_nil, ExtVal.eval, kgBasesFn] at hPost
    rw [hBufNext504]
    exact BufFuncMReaches.ret ⟨43, _, rfl, hPost⟩

private theorem rej2_lane_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (L7 : Nat → BitVec 128) (lane : Nat) (hLane : lane < 4)
    {cands : List Nat} {sampled : Nat} {hws : List (BitVec 16)}
    {buf stack : List (BitVec 8)}
    (hRaw : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv cands sampled hws)
    (hBufLen : buf.length = 168) (hLen : stack.length = 25440)
    (hCntEq : (stack.drop (25040 + 8 * lane)).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 sampled))
    (hBufEq : (stack.drop (23504 + 168 * lane)).take 168 = buf)
    (hPack : (stack.drop (2384 + 544 * lane)).take 544 =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws)
    (hCont : ∀ (sampled' : Nat) (hws' : List (BitVec 16)) (stack' : List (BitVec 8)),
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv
        (cands ++ parseRej12Candidates buf) sampled' hws' →
      stack'.length = 25440 →
      (stack'.drop (2384 + 544 * lane)).take 544 =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws' →
      (stack'.drop (25040 + 8 * lane)).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 sampled') →
      (∀ lo n, kgDisjointRange lo n (2384 + 544 * lane) 544 = true →
        kgDisjointRange lo n (25040 + 8 * lane) 8 = true →
        (stack'.drop lo).take n = (stack.drop lo).take n) →
      if lane + 1 = 4 then
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 140
          ((b140EntrySArgs c L7).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
          rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 102
          ((b102LaneSArgs c L7 (lane + 1)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
          rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 102
      ((b102LaneSArgs c L7 lane).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  have ⟨hCntAddr, hDstAddr, hLaneAdd, hBufNext168⟩ := kg_rejLane_addr_helpers (ab 0) hLane 23504 168
  have h102Ops : (kgBlk 102).ops = [ Op.pure (.bin .mul .w64) [0, 19], Op.pure (.bin .add .w64) [26, 0],
      Op.pure (.const .w64 3#64) [], Op.pure (.bin .shl .w64) [3, 0], Op.pure (.bin .add .w64) [27, 0],
      Op.load .w64 0, Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 7],
      Op.pure (.const .w64 1#64) [], Op.pure (.bin .add .w64) [9, 0], Op.pure (.const .w64 0#64) [],
      Op.pure (.bin .or .w64) [0, 37], Op.pure (.const .w32 7#32) [], Op.pure (.zext .w32 .w64) [0] ] := rfl
  have h102Term : (kgBlk 102).term = Term.br 105 [41, 40, 39, 38, 37, 36, 35, 34, 6, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 4, 8, 12, 2, 0] := rfl
  have h101Ops : (kgBlk 101).ops = [ Op.pure (.const .w64 4#64) [], Op.pure (.bin .sub .w64) [2, 0],
      Op.pure (.const .w64 0#64) [], Op.pure (.cmp .slt .w64) [1, 0], Op.pure (.cmp .eq .w64) [2, 1],
      Op.pure (.cmp .uge .w64) [6, 4], Op.pure (.ovf .subS .w64) [7, 5], Op.pure (.const .w64 168#64) [],
      Op.pure (.bin .add .w64) [36, 0], Op.pure (.const .w64 3#64) [], Op.pure (.bin .shl .w64) [31, 0],
      Op.pure (.bin .add .w64) [36, 0], Op.store .w64 0 12 ] := rfl
  have h101Term : (kgBlk 101).term = Term.condBr 7 140 [41, 39, 38, 37, 36, 35, 34, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14]
      102 [41, 3, 39, 38, 37, 36, 35, 34, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13] := rfl
  refine BufReachesAux.stepMid 102 _ rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx)
    (fun out m' => ∃ nb nvs, out = .jump nb nvs rs ∧
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop nb nvs rs m' arm64BufRawSem)
    ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h) (fun nb nvs nrs m' ⟨nb', nvs', hJ, hR⟩ => by cases hJ; exact hR)
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 Mem2RegPlan.empty envCtx.symAddr ab cfg.tlsBase 102 (kgBlk_getElem? 102 rfl),
      promoteBlock_ops_empty Mem2RegPlan.empty 102 _ rfl rfl, h102Ops, h102Term]
  simp only [b102LaneSArgs, List.map_cons, List.map_nil, ExtVal.eval, kgBasesFn,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    evalPromotedOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.as64,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, dite_true, envGet, envGetList]
  rw [hCntAddr]
  refine BufFuncMReaches.load_at (idx := 0) rfl (bufCell_read_w64 hLen (by omega) hCntEq) ?_
  simp only [evalPromotedTerm, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    envGet, envGetList, List.map_cons, List.map_nil]
  refine BufFuncMReaches.ret ⟨105, _, rfl, ?_⟩
  rw [hDstAddr, BitVec.zero_or, hLaneAdd, BitVec.zero_or, show BitVec.zeroExtend W.w64.bits 7#32 = 7#64 from rfl]
  let ctx105 : List Val :=
    [ .int .w64 (c + 1#64), .int .w64 (ab 0 + BitVec.ofNat 64 (23504 + 168 * lane + 11)),
      .int .w64 (ab 0 + 2384#64), .int .w64 (envCtx.symAddr 4), .int .w64 (ab 0 + 25040#64),
      .int .w64 (ab 0 + 23504#64), .int .w64 (ab 0 + 23768#64), .int .w64 (ab 0 + 25504#64),
      .int .w64 (BitVec.ofNat 64 lane), .int .w64 544#64, .int .w64 (ab 0 + 23515#64), .int .w64 256#64,
      .v128 (L7 15), .int .w64 c, .v128 (L7 14), .v128 (L7 23), .v128 (L7 18), .v128 (L7 20),
      .v128 (L7 19), .v128 (L7 21), .v128 (L7 16), .v128 (L7 11), .v128 (L7 6), .v128 (L7 24),
      .v128 (L7 12), .v128 (L7 8), .v128 (L7 0), .v128 (L7 13) ]
  have hLoop := kg_rejChunkLoop_bufReaches (envCtx := envCtx) (cfg := cfg) (ab := ab) (Stop := Stop) (rs := rs)
    (nctx := 28) (bHdr := 105) (bAdd := 103) (bStep := 104) (bDone := 101) (bLadder := 106)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl checkRejLadder_rej2
    (ctx := ctx105) (laneVal := .int .w64 (BitVec.ofNat 64 (lane + 1)))
    (dstOff := 2384 + 544 * lane) (baseBuf := 23504 + 168 * lane) (total := 7) (buf := buf)
    rfl (by omega) (by omega) ((MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega)) (by omega)
    7 0 rfl (by decide) cands sampled hws stack hRaw hLen (by simpa using hBufEq) hPack
  simp only [Nat.mul_zero, Nat.add_zero] at hLoop
  refine hLoop ?_
  intro sampled1 hws1 stack1 hRaw1 hLen1 hPack1 hDisj1
  refine BufReachesAux.stepMid 101 _ rs (BufCell.init (ab 0) .full stack1 :: kgRoBufCells envCtx)
    (fun out m' => ∃ nb nvs, out = .jump nb nvs rs ∧
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop nb nvs rs m' arm64BufRawSem)
    ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h) (fun nb nvs nrs m' ⟨nb', nvs', hJ, hR⟩ => by cases hJ; exact hR)
  rw [evalPromotedBlockStep_of_eq mlkemV5KyberKg_l1 Mem2RegPlan.empty envCtx.symAddr ab cfg.tlsBase 101 (kgBlk_getElem? 101 rfl),
      promoteBlock_ops_empty Mem2RegPlan.empty 101 _ rfl rfl, h101Ops, h101Term]
  simp only [ctx105, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
    List.map_cons, List.map_nil, evalPromotedOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
    Val.asInt, Val.as64, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, dite_true, envGet, envGetList]
  rw [hCntAddr]
  refine BufFuncMReaches.store_at (idx := 0) rfl (bufCell_write_w64 hLen1 (by omega)) ?_
  simp only [evalPromotedTerm, Val.asBool, envGet, envGetList, List.map_cons, List.map_nil,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have ⟨hLen2, hPack2, hCnt2, hDisjAll⟩ := kg_rejLane_cnt_write_props hLane hLen1 hPack1 hDisj1 (sampled1 := sampled1)
  rw [kg_rejLane_cands_eq (total := 7) (by omega)] at hRaw1
  have hPost := hCont sampled1 hws1 _ hRaw1 hLen2 hPack2 hCnt2 hDisjAll
  by_cases hDone : lane + 1 = 4
  · simp only [show (BitVec.ofNat 64 (lane + 1) - 4#64 == 0#64) = true by rw [hDone]; rfl, ite_true]
    simp only [hDone, ite_true] at hPost
    exact BufFuncMReaches.ret ⟨140, _, rfl, hPost⟩
  · have hNe4 : (BitVec.ofNat 64 (lane + 1) - 4#64 == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have hN := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hN; omega
    simp only [hNe4, Bool.false_eq_true, ite_false]
    simp only [hDone, ite_false, b102LaneSArgs, List.map_cons, List.map_nil, ExtVal.eval, kgBasesFn] at hPost
    rw [hBufNext168]
    exact BufFuncMReaches.ret ⟨102, _, rfl, hPost⟩

private theorem kg_rej4Lanes_seq
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {bLane bExit : BlockId} {laneArgs : Nat → List Val} {exitArgs : List Val}
    {bufBase bufStride : Nat}
    (hBufDisj : ∀ lane < 4, ∀ lane' < 4,
      kgDisjointRange (bufBase + bufStride * lane) bufStride (2384 + 544 * lane') 544 = true ∧
      kgDisjointRange (bufBase + bufStride * lane) bufStride (25040 + 8 * lane') 8 = true)
    (hStep : ∀ (lane : Nat) (_hLane : lane < 4) {cands : List Nat} {sampled : Nat} {hws : List (BitVec 16)}
      {buf stack : List (BitVec 8)},
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv cands sampled hws →
      buf.length = bufStride → stack.length = 25440 →
      (stack.drop (25040 + 8 * lane)).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 sampled) →
      (stack.drop (bufBase + bufStride * lane)).take bufStride = buf →
      (stack.drop (2384 + 544 * lane)).take 544 =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws →
      (∀ (sampled' : Nat) (hws' : List (BitVec 16)) (stack' : List (BitVec 8)),
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv
          (cands ++ parseRej12Candidates buf) sampled' hws' →
        stack'.length = 25440 →
        (stack'.drop (2384 + 544 * lane)).take 544 =
          LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws' →
        (stack'.drop (25040 + 8 * lane)).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 sampled') →
        (∀ lo n, kgDisjointRange lo n (2384 + 544 * lane) 544 = true →
          kgDisjointRange lo n (25040 + 8 * lane) 8 = true →
          (stack'.drop lo).take n = (stack.drop lo).take n) →
        if lane + 1 = 4 then
          BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bExit
            exitArgs rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem
        else
          BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bLane
            (laneArgs (lane + 1)) rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bLane
        (laneArgs lane) rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem)
    {c0 c1 c2 c3 : List Nat} {d0 d1 d2 d3 : Nat} {hws0 hws1 hws2 hws3 : List (BitVec 16)}
    {buf0 buf1 buf2 buf3 stack : List (BitVec 8)}
    (hR0 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c0 d0 hws0)
    (hR1 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c1 d1 hws1)
    (hR2 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c2 d2 hws2)
    (hR3 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c3 d3 hws3)
    (hLen : stack.length = 25440)
    (hP0 : (stack.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws0)
    (hP1 : (stack.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1)
    (hP2 : (stack.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws2)
    (hP3 : (stack.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws3)
    (hC0 : (stack.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d0))
    (hC1 : (stack.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d1))
    (hC2 : (stack.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d2))
    (hC3 : (stack.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d3))
    (hB0 : buf0.length = bufStride) (hB1 : buf1.length = bufStride) (hB2 : buf2.length = bufStride) (hB3 : buf3.length = bufStride)
    (hS0 : (stack.drop (bufBase + bufStride * 0)).take bufStride = buf0)
    (hS1 : (stack.drop (bufBase + bufStride * 1)).take bufStride = buf1)
    (hS2 : (stack.drop (bufBase + bufStride * 2)).take bufStride = buf2)
    (hS3 : (stack.drop (bufBase + bufStride * 3)).take bufStride = buf3)
    (hCont : ∀ (d0' d1' d2' d3' : Nat) (hws0' hws1' hws2' hws3' : List (BitVec 16)) (stack' : List (BitVec 8)),
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (c0 ++ parseRej12Candidates buf0) d0' hws0' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (c1 ++ parseRej12Candidates buf1) d1' hws1' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (c2 ++ parseRej12Candidates buf2) d2' hws2' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (c3 ++ parseRej12Candidates buf3) d3' hws3' →
      stack'.length = 25440 →
      (stack'.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws0' →
      (stack'.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1' →
      (stack'.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws2' →
      (stack'.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws3' →
      (stack'.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d0') →
      (stack'.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d1') →
      (stack'.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d2') →
      (stack'.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d3') →
      (∀ lo n, kgDisjointRange lo n 2384 2176 = true → kgDisjointRange lo n 25040 32 = true →
        (stack'.drop lo).take n = (stack.drop lo).take n) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bExit
        exitArgs rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop bLane
      (laneArgs 0) rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  refine hStep 0 (by decide) hR0 hB0 hLen hC0 hS0 hP0 ?_
  intro d0' hws0' st1 hR0' hL1 hP0_1 hC0_1 hD1
  simp only [show ¬(0 + 1 = 4) by decide, ite_false]
  refine hStep 1 (by decide) hR1 hB1 hL1
    ((hD1 25048 8 (by decide) (by decide)).trans hC1)
    ((hD1 _ _ (hBufDisj 1 (by decide) 0 (by decide)).1 (hBufDisj 1 (by decide) 0 (by decide)).2).trans hS1)
    ((hD1 2928 544 (by decide) (by decide)).trans hP1) ?_
  intro d1' hws1' st2 hR1' hL2 hP1_2 hC1_2 hD2
  simp only [show ¬(1 + 1 = 4) by decide, ite_false]
  refine hStep 2 (by decide) hR2 hB2 hL2
    ((hD2 25056 8 (by decide) (by decide)).trans ((hD1 25056 8 (by decide) (by decide)).trans hC2))
    ((hD2 _ _ (hBufDisj 2 (by decide) 1 (by decide)).1 (hBufDisj 2 (by decide) 1 (by decide)).2).trans
      ((hD1 _ _ (hBufDisj 2 (by decide) 0 (by decide)).1 (hBufDisj 2 (by decide) 0 (by decide)).2).trans hS2))
    ((hD2 3472 544 (by decide) (by decide)).trans ((hD1 3472 544 (by decide) (by decide)).trans hP2)) ?_
  intro d2' hws2' st3 hR2' hL3 hP2_3 hC2_3 hD3
  simp only [show ¬(2 + 1 = 4) by decide, ite_false]
  refine hStep 3 (by decide) hR3 hB3 hL3
    ((hD3 25064 8 (by decide) (by decide)).trans ((hD2 25064 8 (by decide) (by decide)).trans ((hD1 25064 8 (by decide) (by decide)).trans hC3)))
    ((hD3 _ _ (hBufDisj 3 (by decide) 2 (by decide)).1 (hBufDisj 3 (by decide) 2 (by decide)).2).trans
      ((hD2 _ _ (hBufDisj 3 (by decide) 1 (by decide)).1 (hBufDisj 3 (by decide) 1 (by decide)).2).trans
        ((hD1 _ _ (hBufDisj 3 (by decide) 0 (by decide)).1 (hBufDisj 3 (by decide) 0 (by decide)).2).trans hS3)))
    ((hD3 4016 544 (by decide) (by decide)).trans ((hD2 4016 544 (by decide) (by decide)).trans ((hD1 4016 544 (by decide) (by decide)).trans hP3))) ?_
  intro d3' hws3' st4 hR3' hL4 hP3_4 hC3_4 hD4
  simp only [show (3 + 1 = 4) by decide, ite_true]
  exact hCont d0' d1' d2' d3' hws0' hws1' hws2' hws3' st4 hR0' hR1' hR2' hR3' hL4
    ((hD4 2384 544 (by decide) (by decide)).trans ((hD3 2384 544 (by decide) (by decide)).trans ((hD2 2384 544 (by decide) (by decide)).trans hP0_1)))
    ((hD4 2928 544 (by decide) (by decide)).trans ((hD3 2928 544 (by decide) (by decide)).trans hP1_2))
    ((hD4 3472 544 (by decide) (by decide)).trans hP2_3) hP3_4
    ((hD4 25040 8 (by decide) (by decide)).trans ((hD3 25040 8 (by decide) (by decide)).trans ((hD2 25040 8 (by decide) (by decide)).trans hC0_1)))
    ((hD4 25048 8 (by decide) (by decide)).trans ((hD3 25048 8 (by decide) (by decide)).trans hC1_2))
    ((hD4 25056 8 (by decide) (by decide)).trans hC2_3) hC3_4
    (fun lo n hDD hDC => by
      rw [kgDisjointRange, MlKemV5SymEngine.disjointRange_iff] at hDD hDC
      exact (hD4 lo n ((MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega)) ((MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega))).trans
        ((hD3 lo n ((MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega)) ((MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega))).trans
        ((hD2 lo n ((MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega)) ((MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega))).trans
        (hD1 lo n ((MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega)) ((MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega))))))

private theorem rej1_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (L3 L5 : Nat → BitVec 128)
    {buf0 buf1 buf2 buf3 stack : List (BitVec 8)}
    (hLen : stack.length = 25440)
    (hZeroDst : (stack.drop 2384).take 2176 = List.replicate 2176 0#8)
    (hZeroCnt : (stack.drop 25040).take 32 = List.replicate 32 0#8)
    (hB0 : buf0.length = 504) (hB1 : buf1.length = 504) (hB2 : buf2.length = 504) (hB3 : buf3.length = 504)
    (hS0 : (stack.drop 21072).take 504 = buf0) (hS1 : (stack.drop 21576).take 504 = buf1)
    (hS2 : (stack.drop 22080).take 504 = buf2) (hS3 : (stack.drop 22584).take 504 = buf3)
    (hCont : ∀ (d0 d1 d2 d3 : Nat) (hws0 hws1 hws2 hws3 : List (BitVec 16)) (stack' : List (BitVec 8)),
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (parseRej12Candidates buf0) d0 hws0 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (parseRej12Candidates buf1) d1 hws1 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (parseRej12Candidates buf2) d2 hws2 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (parseRej12Candidates buf3) d3 hws3 →
      stack'.length = 25440 →
      (stack'.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws0 →
      (stack'.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1 →
      (stack'.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws2 →
      (stack'.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws3 →
      (stack'.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d0) →
      (stack'.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d1) →
      (stack'.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d2) →
      (stack'.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d3) →
      (∀ lo n, kgDisjointRange lo n 2384 2176 = true → kgDisjointRange lo n 25040 32 = true →
        (stack'.drop lo).take n = (stack.drop lo).take n) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 81
        ((b81EntrySArgs c L3 L5).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 43
      ((b43EntrySArgs c L3 L5).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  have hInitRaw := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.rejSlotClampedInv_init.1
  have hZP := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE_replicate_zero 272
  have hZ8 : Arm64.leBytes64 (BitVec.ofNat 64 0) = List.replicate 8 0#8 := by decide
  have hSubZ : ∀ base len subOff subLen, (stack.drop base).take len = List.replicate len 0#8 → subOff + subLen ≤ len →
      (stack.drop (base + subOff)).take subLen = List.replicate subLen 0#8 := by
    intro base len subOff subLen hEq hF
    rw [← MlKemV5SymEngine.slice_of_slice hF, hEq, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  refine kg_rej4Lanes_seq (bLane := 43) (bExit := 81)
    (laneArgs := fun l => (b43LaneSArgs c L3 L5 l).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
    (exitArgs := (b81EntrySArgs c L3 L5).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
    (bufBase := 21072) (bufStride := 504)
    (fun _ hl _ hl' => ⟨(MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega), (MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega)⟩)
    (fun l hl => rej1_lane_bufReaches c L3 L5 l hl)
    hInitRaw hInitRaw hInitRaw hInitRaw hLen
    (by rw [hZP]; exact hSubZ 2384 2176 0 544 hZeroDst (by omega))
    (by rw [hZP]; exact hSubZ 2384 2176 544 544 hZeroDst (by omega))
    (by rw [hZP]; exact hSubZ 2384 2176 1088 544 hZeroDst (by omega))
    (by rw [hZP]; exact hSubZ 2384 2176 1632 544 hZeroDst (by omega))
    (by rw [hZ8]; exact hSubZ 25040 32 0 8 hZeroCnt (by omega))
    (by rw [hZ8]; exact hSubZ 25040 32 8 8 hZeroCnt (by omega))
    (by rw [hZ8]; exact hSubZ 25040 32 16 8 hZeroCnt (by omega))
    (by rw [hZ8]; exact hSubZ 25040 32 24 8 hZeroCnt (by omega))
    hB0 hB1 hB2 hB3 hS0 hS1 hS2 hS3 ?_
  intro d0 d1 d2 d3 hws0 hws1 hws2 hws3 st' hR0 hR1 hR2 hR3
  simp only [List.nil_append] at hR0 hR1 hR2 hR3
  exact hCont d0 d1 d2 d3 hws0 hws1 hws2 hws3 st' hR0 hR1 hR2 hR3

private theorem rej2_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (L7 : Nat → BitVec 128)
    {c0 c1 c2 c3 : List Nat} {d0 d1 d2 d3 : Nat} {hws0 hws1 hws2 hws3 : List (BitVec 16)}
    {buf0 buf1 buf2 buf3 stack : List (BitVec 8)}
    (hCl0 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c0 d0 hws0)
    (hCl1 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c1 d1 hws1)
    (hCl2 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c2 d2 hws2)
    (hCl3 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c3 d3 hws3)
    (hLen : stack.length = 25440)
    (hP0 : (stack.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws0)
    (hP1 : (stack.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1)
    (hP2 : (stack.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws2)
    (hP3 : (stack.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws3)
    (hC0 : (stack.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d0))
    (hC1 : (stack.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d1))
    (hC2 : (stack.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d2))
    (hC3 : (stack.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d3))
    (hB0 : buf0.length = 168) (hB1 : buf1.length = 168) (hB2 : buf2.length = 168) (hB3 : buf3.length = 168)
    (hS0 : (stack.drop 23504).take 168 = buf0) (hS1 : (stack.drop 23672).take 168 = buf1)
    (hS2 : (stack.drop 23840).take 168 = buf2) (hS3 : (stack.drop 24008).take 168 = buf3)
    (hCont : ∀ (d0' d1' d2' d3' : Nat) (hws0' hws1' hws2' hws3' : List (BitVec 16)) (stack' : List (BitVec 8)),
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (c0 ++ parseRej12Candidates buf0) d0' hws0' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (c1 ++ parseRej12Candidates buf1) d1' hws1' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (c2 ++ parseRej12Candidates buf2) d2' hws2' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv (c3 ++ parseRej12Candidates buf3) d3' hws3' →
      stack'.length = 25440 →
      (stack'.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws0' →
      (stack'.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1' →
      (stack'.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws2' →
      (stack'.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws3' →
      (stack'.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d0') →
      (stack'.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d1') →
      (stack'.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d2') →
      (stack'.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d3') →
      (∀ lo n, kgDisjointRange lo n 2384 2176 = true → kgDisjointRange lo n 25040 32 = true →
        (stack'.drop lo).take n = (stack.drop lo).take n) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 140
        ((b140EntrySArgs c L7).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 102
      ((b102LaneSArgs c L7 0).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem :=
  kg_rej4Lanes_seq (bLane := 102) (bExit := 140)
    (laneArgs := fun l => (b102LaneSArgs c L7 l).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
    (exitArgs := (b140EntrySArgs c L7).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
    (bufBase := 23504) (bufStride := 168)
    (fun _ hl _ hl' => ⟨(MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega), (MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr (by omega)⟩)
    (fun l hl => rej2_lane_bufReaches c L7 l hl)
    hCl0.1 hCl1.1 hCl2.1 hCl3.1 hLen hP0 hP1 hP2 hP3 hC0 hC1 hC2 hC3 hB0 hB1 hB2 hB3 hS0 hS1 hS2 hS3 hCont

/-! ## 6. Clamps (`b81..b87`, `b140..b143`), Refill Glue (`b88..b100`), & Refill Loop (`b88 → b144`) -/

private def kgClampCond (w : BitVec 64) : Bool :=
  (255#64).ule w && !(w - 255#64 == 0#64)

private def kgClampBv (w : BitVec 64) : BitVec 64 :=
  if kgClampCond w then 256#64 else w

private theorem kgClampCond_ofNat (d : Nat) (hLe : d ≤ 271) :
    kgClampCond (BitVec.ofNat 64 d) = decide (256 ≤ d) := by
  unfold kgClampCond
  by_cases h : 256 ≤ d
  · have h1 : (255#64).ule (BitVec.ofNat 64 d) = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    have h2 : (BitVec.ofNat 64 d - 255#64 == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hEq; have hN := congrArg BitVec.toNat hEq
      simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hN; omega
    simp [h1, h2, h]
  · by_cases h255 : d = 255
    · subst h255; decide
    · have h1 : (255#64).ule (BitVec.ofNat 64 d) = false := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
      simp [h1, h]

private theorem kgClampBv_ofNat (d : Nat) (hLe : d ≤ 271) :
    kgClampBv (BitVec.ofNat 64 d) =
      BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d) := by
  unfold kgClampBv LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled
  rw [kgClampCond_ofNat d hLe]
  by_cases h : 256 ≤ d
  · simp [h, show 255 < d by omega]
  · simp [h, show ¬ 255 < d by omega]

private theorem not_ule256_ofNat (d : Nat) (hLe : d ≤ 271) :
    (!((256#64).ule (BitVec.ofNat 64 d))) = decide (d < 256) := by
  by_cases h : d < 256
  · have hF : (256#64).ule (BitVec.ofNat 64 d) = false := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    simp [hF, h]
  · have hT : (256#64).ule (BitVec.ofNat 64 d) = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    simp [hT, h]

private def cnt4C8 (w0 w1 w2 w3 : BitVec 64) : List (Nat × ExtVal) :=
  [(25040, .val (.int .w64 w0)), (25048, .val (.int .w64 w1)),
   (25056, .val (.int .w64 w2)), (25064, .val (.int .w64 w3))]

private theorem cache8Match_cnt4 (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) {stack : List (BitVec 8)}
    {w0 w1 w2 w3 : BitVec 64}
    (h0 : (stack.drop 25040).take 8 = Arm64.leBytes64 w0)
    (h1 : (stack.drop 25048).take 8 = Arm64.leBytes64 w1)
    (h2 : (stack.drop 25056).take 8 = Arm64.leBytes64 w2)
    (h3 : (stack.drop 25064).take 8 = Arm64.leBytes64 w3) :
    Cache8Match (kgBasesFn ab0 envCtx) stack (cnt4C8 w0 w1 w2 w3) := by
  intro p hp; simp only [cnt4C8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    exact ⟨by dsimp only; decide, rfl, by simp only [ExtVal.eval, encodeLE_w64_eq_leBytes64]; first | exact h0 | exact h1 | exact h2 | exact h3⟩

private theorem cnt4_of_cache8Match {ab0 : BitVec 64} {envCtx : Arm64EnvCtx} {stack : List (BitVec 8)}
    {w0 w1 w2 w3 : BitVec 64}
    (h : Cache8Match (kgBasesFn ab0 envCtx) stack (cnt4C8 w0 w1 w2 w3)) :
    (stack.drop 25040).take 8 = Arm64.leBytes64 w0 ∧
    (stack.drop 25048).take 8 = Arm64.leBytes64 w1 ∧
    (stack.drop 25056).take 8 = Arm64.leBytes64 w2 ∧
    (stack.drop 25064).take 8 = Arm64.leBytes64 w3 :=
  ⟨by simpa [ExtVal.eval, encodeLE_w64_eq_leBytes64] using (h (25040, .val (.int .w64 w0)) (by simp [cnt4C8])).2.2,
   by simpa [ExtVal.eval, encodeLE_w64_eq_leBytes64] using (h (25048, .val (.int .w64 w1)) (by simp [cnt4C8])).2.2,
   by simpa [ExtVal.eval, encodeLE_w64_eq_leBytes64] using (h (25056, .val (.int .w64 w2)) (by simp [cnt4C8])).2.2,
   by simpa [ExtVal.eval, encodeLE_w64_eq_leBytes64] using (h (25064, .val (.int .w64 w3)) (by simp [cnt4C8])).2.2⟩

private def b88EntrySArgs (c : BitVec 64) (L3 L5 : Nat → BitVec 128) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .ptr 0 23504, .ptr 0 23768, .ptr 0 25504, .val (.v128 (L3 22)),
    .val (.int .w64 544#64), .ptr 0 23515, .val (.int .w64 256#64), .val (.v128 (L3 0)),
    .val (.int .w64 c), .val (.v128 (L3 9)), .val (.v128 (L3 1)), .val (.v128 (L3 8)),
    .val (.v128 (L5 14)), .val (.v128 (L3 24)), .val (.v128 (L3 13)), .val (.v128 (L3 2)),
    .val (.v128 (L3 17)), .val (.v128 (L3 16)), .val (.v128 (L5 20)), .val (.v128 (L3 7)),
    .val (.v128 (L5 22)), .val (.v128 (L3 11)), .val (.v128 (L3 12)), .val (.v128 (L3 18)),
    .val (.v128 (L3 21)), .val (.v128 (L5 6)), .val (.v128 (L5 21)), .val (.v128 (L5 12)),
    .val (.v128 (L3 4)), .val (.v128 (L3 10)), .val (.v128 (L3 23)), .val (.v128 (L5 19)),
    .val (.v128 (L3 20)), .val (.v128 (L5 13)) ]

private def b144EntrySArgs (c : BitVec 64) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .ptr 0 23768, .ptr 0 25504, .val (.int .w64 544#64), .val (.int .w64 c) ]

private def b81ReadK3Idx : List (Nat × Nat) :=
  [(1120, 10), (1136, 11), (1152, 8), (1184, 21), (1984, 23), (2112, 7), (2128, 13), (2256, 9), (2304, 24), (2368, 4)]

private def b81ReadK5Idx : List (Nat × Nat) :=
  [(1168, 21), (1664, 22), (2240, 14)]

private def b81WrBoxes : List (Nat × Nat) := [(25040, 32)]

private def clamp1InC16 (L3 L5 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  mkLaneSpillsFn b81ReadK3Idx L3 ++ mkLaneSpillsFn b81ReadK5Idx L5

private theorem clamp1_path_T (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c w0 w1 w2 w3 : BitVec 64) (L3 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some true, none] 81 88 (b81EntrySArgs c L3 L5) (b88EntrySArgs c L3 L5)
      none (clamp1InC16 L3 L5) (cnt4C8 w0 w1 w2 w3) b81WrBoxes []
      (cnt4C8 (kgClampBv w0) (kgClampBv w1) (kgClampBv w2) (kgClampBv w3))
      [(!((256#64).ule w3), true)] stack := ⟨by rfl_kernel⟩

private theorem clamp1_path_FT (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c w0 w1 w2 w3 : BitVec 64) (L3 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some false, some true, none] 81 88 (b81EntrySArgs c L3 L5) (b88EntrySArgs c L3 L5)
      none (clamp1InC16 L3 L5) (cnt4C8 w0 w1 w2 w3) b81WrBoxes []
      (cnt4C8 (kgClampBv w0) (kgClampBv w1) (kgClampBv w2) (kgClampBv w3))
      [(!((256#64).ule w3), false), (!((256#64).ule w2), true)] stack := ⟨by rfl_kernel⟩

private theorem clamp1_path_FFT (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c w0 w1 w2 w3 : BitVec 64) (L3 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some false, some false, some true, none] 81 88 (b81EntrySArgs c L3 L5) (b88EntrySArgs c L3 L5)
      none (clamp1InC16 L3 L5) (cnt4C8 w0 w1 w2 w3) b81WrBoxes []
      (cnt4C8 (kgClampBv w0) (kgClampBv w1) (kgClampBv w2) (kgClampBv w3))
      [(!((256#64).ule w3), false), (!((256#64).ule w2), false), (!((256#64).ule w1), true)] stack := ⟨by rfl_kernel⟩

private theorem clamp1_path_FFFF (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c w0 w1 w2 w3 : BitVec 64) (L3 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some false, some false, some false, some false, none] 81 88 (b81EntrySArgs c L3 L5) (b88EntrySArgs c L3 L5)
      none (clamp1InC16 L3 L5) (cnt4C8 w0 w1 w2 w3) b81WrBoxes []
      (cnt4C8 (kgClampBv w0) (kgClampBv w1) (kgClampBv w2) (kgClampBv w3))
      [(!((256#64).ule w3), false), (!((256#64).ule w2), false), (!((256#64).ule w1), false), (kgClampCond w0, false)] stack := ⟨by rfl_kernel⟩

private theorem clamp1_path_FFFT (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c w0 w1 w2 w3 : BitVec 64) (L3 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some false, some false, some false, some true] 81 144 (b81EntrySArgs c L3 L5) (b144EntrySArgs c)
      none (clamp1InC16 L3 L5) (cnt4C8 w0 w1 w2 w3) b81WrBoxes []
      (cnt4C8 (kgClampBv w0) (kgClampBv w1) (kgClampBv w2) (kgClampBv w3))
      [(!((256#64).ule w3), false), (!((256#64).ule w2), false), (!((256#64).ule w1), false), (kgClampCond w0, true)] stack := ⟨by rfl_kernel⟩

private theorem clamp1_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (hAlign : (ab 0).toNat % 16 = 0) (s0 s1 s2 s3 : KeccakState)
    {c0 c1 c2 c3 : List Nat} {d0 d1 d2 d3 : Nat} {hws0 hws1 hws2 hws3 : List (BitVec 16)} {stack : List (BitVec 8)}
    (hR0 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c0 d0 hws0)
    (hR1 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c1 d1 hws1)
    (hR2 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c2 d2 hws2)
    (hR3 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c3 d3 hws3)
    (hLen : stack.length = 25440)
    (hSp3 : SpillsMatch stack (mkLaneSpills k3SavedIdx s0 s1))
    (hSp5 : SpillsMatch stack (mkLaneSpills k5SavedIdx s2 s3))
    (hC0 : (stack.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d0))
    (hC1 : (stack.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d1))
    (hC2 : (stack.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d2))
    (hC3 : (stack.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d3))
    (hDone : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b81WrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c0 256 hws0 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c1 256 hws1 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c2 256 hws2 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c3 256 hws3 →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 144
        ((b144EntrySArgs c).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem)
    (hMore : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b81WrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d0 < 256 ∨
       LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d1 < 256 ∨
       LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d2 < 256 ∨
       LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d3 < 256) →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c0
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d0) hws0 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d1) hws1 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c2
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d2) hws2 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c3
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d3) hws3 →
      (stack'.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d0)) →
      (stack'.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d1)) →
      (stack'.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d2)) →
      (stack'.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d3)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 88
        ((b88EntrySArgs c (fun k => KeccakNeonDefs.dualLane s0 s1 k) (fun k => KeccakNeonDefs.dualLane s2 s3 k)).map
          (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 81
      ((b81EntrySArgs c (fun k => KeccakNeonDefs.dualLane s0 s1 k) (fun k => KeccakNeonDefs.dualLane s2 s3 k)).map
        (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  have hLe0 : d0 ≤ 271 := by rcases hR0.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  have hLe1 : d1 ≤ 271 := by rcases hR1.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  have hLe2 : d2 ≤ 271 := by rcases hR2.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  have hLe3 : d3 ≤ 271 := by rcases hR3.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  have hIn16 : SpillsMatch stack (clamp1InC16 (fun k => KeccakNeonDefs.dualLane s0 s1 k) (fun k => KeccakNeonDefs.dualLane s2 s3 k)) :=
    spillsMatch_append
      (fun _ hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hSp3 _ (List.mem_map.mpr ⟨q, (by decide : ∀ x ∈ b81ReadK3Idx, x ∈ k3SavedIdx) q hq, rfl⟩))
      (fun _ hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hSp5 _ (List.mem_map.mpr ⟨q, (by decide : ∀ x ∈ b81ReadK5Idx, x ∈ k5SavedIdx) q hq, rfl⟩))
  have hIn8 := cache8Match_cnt4 (ab 0) envCtx hC0 hC1 hC2 hC3
  have hClLt : ∀ d, d < 256 → LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d < 256 := by
    intro d hd; simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled]; split <;> omega
  have hMkMore : ∀ (_hOr : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d0 < 256 ∨
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d1 < 256 ∨
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d2 < 256 ∨
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d3 < 256)
      (stack' : List (BitVec 8)), stack'.length = 25440 →
      (∀ lo n, allDisjoint b81WrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' [] →
      Cache8Match (kgBasesFn (ab 0) envCtx) stack'
        (cnt4C8 (kgClampBv (BitVec.ofNat 64 d0)) (kgClampBv (BitVec.ofNat 64 d1))
          (kgClampBv (BitVec.ofNat 64 d2)) (kgClampBv (BitVec.ofNat 64 d3))) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 88
        ((b88EntrySArgs c (fun k => KeccakNeonDefs.dualLane s0 s1 k) (fun k => KeccakNeonDefs.dualLane s2 s3 k)).map
          (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem := by
    intro hOr stack' hL' hP' _ hOut8
    have ⟨hc0, hc1, hc2, hc3⟩ := cnt4_of_cache8Match hOut8
    rw [kgClampBv_ofNat d0 hLe0] at hc0; rw [kgClampBv_ofNat d1 hLe1] at hc1
    rw [kgClampBv_ofNat d2 hLe2] at hc2; rw [kgClampBv_ofNat d3 hLe3] at hc3
    exact hMore stack' hL' hP' hOr hR0.clamp hR1.clamp hR2.clamp hR3.clamp hc0 hc1 hc2 hc3
  let L3 := fun k => KeccakNeonDefs.dualLane s0 s1 k
  let L5 := fun k => KeccakNeonDefs.dualLane s2 s3 k
  let w0 := BitVec.ofNat 64 d0; let w1 := BitVec.ofNat 64 d1
  let w2 := BitVec.ofNat 64 d2; let w3 := BitVec.ofNat 64 d3
  by_cases h3 : d3 < 256
  · exact bufReaches_kgPath hAlign hLen (clamp1_path_T (ab 0) envCtx c w0 w1 w2 w3 L3 L5 stack)
      (fun _ _ h => nomatch h) hIn16 hIn8
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; simp [w3, not_ule256_ofNat d3 hLe3, h3])
      (hMkMore (Or.inr (Or.inr (Or.inr (hClLt d3 h3)))))
  · by_cases h2 : d2 < 256
    · exact bufReaches_kgPath hAlign hLen (clamp1_path_FT (ab 0) envCtx c w0 w1 w2 w3 L3 L5 stack)
        (fun _ _ h => nomatch h) hIn16 hIn8
        (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp [w2, w3, not_ule256_ofNat, hLe2, hLe3, h2, h3])
        (hMkMore (Or.inr (Or.inr (Or.inl (hClLt d2 h2)))))
    · by_cases h1 : d1 < 256
      · exact bufReaches_kgPath hAlign hLen (clamp1_path_FFT (ab 0) envCtx c w0 w1 w2 w3 L3 L5 stack)
          (fun _ _ h => nomatch h) hIn16 hIn8
          (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> simp [w1, w2, w3, not_ule256_ofNat, hLe1, hLe2, hLe3, h1, h2, h3])
          (hMkMore (Or.inr (Or.inl (hClLt d1 h1))))
      · by_cases h0 : d0 < 256
        · exact bufReaches_kgPath hAlign hLen (clamp1_path_FFFF (ab 0) envCtx c w0 w1 w2 w3 L3 L5 stack)
            (fun _ _ h => nomatch h) hIn16 hIn8
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp [w0, w1, w2, w3, not_ule256_ofNat, kgClampCond_ofNat, hLe0, hLe1, hLe2, hLe3, h1, h2, h3, show ¬ 256 ≤ d0 by omega])
            (hMkMore (Or.inl (hClLt d0 h0)))
        · refine bufReaches_kgPath hAlign hLen (clamp1_path_FFFT (ab 0) envCtx c w0 w1 w2 w3 L3 L5 stack)
            (fun _ _ h => nomatch h) hIn16 hIn8
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp [w0, w1, w2, w3, not_ule256_ofNat, kgClampCond_ofNat, hLe0, hLe1, hLe2, hLe3, h1, h2, h3, show 256 ≤ d0 by omega])
            fun stack' hL' hP' _ _ => ?_
          have hEq : ∀ d, ¬ d < 256 → LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d = 256 := by
            intro d hd; simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled]; omega
          exact hDone stack' hL' hP'
            (hEq d0 h0 ▸ hR0.clamp) (hEq d1 h1 ▸ hR1.clamp) (hEq d2 h2 ▸ hR2.clamp) (hEq d3 h3 ▸ hR3.clamp)

/-! ### 6B. Refill Glue Blocks (`b88 → b89`, `b93..b94 → b95`, `b99..b100 → b102`, `b140..b143 → b88/b144`) -/

private def b88ReadK3Idx : List (Nat × Nat) :=
  [(1680, 5), (1760, 6), (1808, 14), (2096, 19), (2288, 3)]

private def b88WrSlots : List (Nat × Nat) :=
  [(2208, 16), (2192, 16), (2224, 16), (1040, 16), (1664, 16), (2240, 16), (1712, 16), (1168, 16)]

private def b88OutK5Idx : List (Nat × Nat) :=
  [(1040, 20), (1168, 21), (1664, 22), (1712, 12), (2192, 13), (2208, 19), (2224, 6), (2240, 14)]

private def k5RefillInIdx : List (Nat × Nat) :=
  k5SavedIdx.filter fun p => !([1040, 1168, 1712, 2192, 2208, 2224, 2240].contains p.1)

private theorem b88_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c : BitVec 64) (L3 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none] 88 89 (b88EntrySArgs c L3 L5)
      (k6Meta.loopSArgs (c, c + 1#64) L3)
      none (mkLaneSpillsFn b88ReadK3Idx L3) [] b88WrSlots
      (mkLaneSpillsFn b88OutK5Idx L5) [] [] stack := ⟨by rfl_kernel⟩

private theorem b88_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (hAlign : (ab 0).toNat % 16 = 0) (s0 s1 s2 s3 : KeccakState) {stack : List (BitVec 8)}
    (hLen : stack.length = 25440)
    (hSp3 : SpillsMatch stack (mkLaneSpills k3SavedIdx s0 s1))
    (hSp5 : SpillsMatch stack (mkLaneSpills k5RefillInIdx s2 s3))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b88WrSlots lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (k6Meta.loopSpills (fun k => KeccakNeonDefs.dualLane s0 s1 k)) →
      SpillsMatch stack' (mkLaneSpills k5SavedIdx s2 s3) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 89
        ((k6Meta.loopSArgs (c, c + 1#64) (fun k => KeccakNeonDefs.dualLane s0 s1 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 88
      ((b88EntrySArgs c (fun k => KeccakNeonDefs.dualLane s0 s1 k) (fun k => KeccakNeonDefs.dualLane s2 s3 k)).map
        (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  have hIn16 : SpillsMatch stack (mkLaneSpills b88ReadK3Idx s0 s1) := fun _ hp => by
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hSp3 _ (List.mem_map.mpr ⟨q, (by decide : ∀ x ∈ b88ReadK3Idx, x ∈ k3SavedIdx) q hq, rfl⟩)
  refine bufReaches_kgPath hAlign hLen (b88_path_ok (ab 0) envCtx c _ _ stack)
    (fun _ _ h => nomatch h) hIn16 (cache8Match_nil _ _) (fun _ h => nomatch h) fun stack' hL' hP' hOut16 _ => ?_
  refine hCont stack' hL' hP' ?_ ?_
  · intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have ⟨hF, hE⟩ := hSp3 _ (List.mem_map.mpr ⟨q, (by decide : ∀ x ∈ k6Meta.loopSpillIdx, x ∈ k3SavedIdx) q hq, rfl⟩)
    exact ⟨hF, (hP' q.1 16 ((by decide : ∀ x ∈ k6Meta.loopSpillIdx, allDisjoint b88WrSlots x.1 16 = true) q hq)).trans hE⟩
  · have hCov : ∀ q ∈ k5SavedIdx, q ∈ b88OutK5Idx ∨ (q ∈ k5RefillInIdx ∧ allDisjoint b88WrSlots q.1 16 = true) := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases hCov q hq with hNew | ⟨hOld, hD⟩
    · exact hOut16 _ (List.mem_map.mpr ⟨q, hNew, rfl⟩)
    · have ⟨hF, hE⟩ := hSp5 _ (List.mem_map.mpr ⟨q, hOld, rfl⟩)
      exact ⟨hF, (hP' q.1 16 hD).trans hE⟩

private def b93b94L5ReadIdx : List (Nat × Nat) :=
  [(1040, 20), (1104, 0), (1168, 21), (1664, 22), (1696, 17), (1712, 12), (1728, 18), (1856, 15),
   (1872, 16), (1888, 7), (1904, 8), (1936, 11), (1952, 23), (2192, 13), (2208, 19), (2224, 6),
   (2240, 14), (2272, 24)]

private def b93b94WrSlots : List (Nat × Nat) :=
  [(1552, 16), (1392, 16), (1568, 16), (1408, 16), (1584, 16), (1424, 16), (1600, 16),
   (1440, 16), (1616, 16), (1456, 16), (1632, 16), (1472, 16), (1648, 16), (1488, 16),
   (1088, 16), (1120, 16), (1824, 16), (2256, 16), (1680, 16), (2288, 16), (1504, 16),
   (1984, 16), (2304, 16), (1184, 16), (1840, 16), (1056, 16), (1792, 16), (2096, 16),
   (1520, 16), (1744, 16), (1808, 16), (1776, 16), (1920, 16), (2128, 16), (1136, 16),
   (1152, 16), (1536, 16), (1760, 16), (2112, 16), (2144, 16), (1072, 16)]

private def b93OutK3Idx : List (Nat × Nat) :=
  [(1056, 20), (1072, 0), (1088, 16), (1120, 10), (1136, 11), (1152, 8), (1184, 21),
   (1680, 5), (1744, 17), (1760, 6), (1776, 12), (1792, 18), (1808, 14), (1984, 23),
   (2096, 19), (2112, 7), (2128, 13), (2144, 22), (2256, 9), (2288, 3), (2304, 24)]

private def b93b94ZippedC16 (L6 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  [ (1536, Ntt768SimdBase.simdZip1_2d (L6 0) (L6 1)), (1520, Ntt768SimdBase.simdZip1_2d (L6 2) (L6 3)),
    (1504, Ntt768SimdBase.simdZip1_2d (L6 4) (L6 5)), (1488, Ntt768SimdBase.simdZip1_2d (L6 6) (L6 7)),
    (1472, Ntt768SimdBase.simdZip1_2d (L6 8) (L6 9)), (1456, Ntt768SimdBase.simdZip1_2d (L6 10) (L6 11)),
    (1440, Ntt768SimdBase.simdZip1_2d (L6 12) (L6 13)), (1424, Ntt768SimdBase.simdZip1_2d (L6 14) (L6 15)),
    (1408, Ntt768SimdBase.simdZip1_2d (L6 16) (L6 17)), (1392, Ntt768SimdBase.simdZip1_2d (L6 18) (L6 19)),
    (1920, Ntt768SimdBase.simdZip2_2d (L6 0) (L6 1)), (1840, Ntt768SimdBase.simdZip2_2d (L6 2) (L6 3)),
    (1824, Ntt768SimdBase.simdZip2_2d (L6 4) (L6 5)), (1648, Ntt768SimdBase.simdZip2_2d (L6 6) (L6 7)),
    (1632, Ntt768SimdBase.simdZip2_2d (L6 8) (L6 9)), (1616, Ntt768SimdBase.simdZip2_2d (L6 10) (L6 11)),
    (1600, Ntt768SimdBase.simdZip2_2d (L6 12) (L6 13)), (1584, Ntt768SimdBase.simdZip2_2d (L6 14) (L6 15)),
    (1568, Ntt768SimdBase.simdZip2_2d (L6 16) (L6 17)), (1552, Ntt768SimdBase.simdZip2_2d (L6 18) (L6 19)) ]

private def lane20Hi64 (v : BitVec 128) : BitVec 64 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1

private theorem lane20Hi64_eq_zext_trunc (v : BitVec 128) :
    lane20Hi64 v = ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 v 1).zeroExtend 128).truncate 64 := by
  unfold lane20Hi64; bv_solve

set_option maxRecDepth 2048 in
private theorem b93_b94_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c : BitVec 64) (L6 L5 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none, none] 93 95 (k6Meta.exitSArgs (c, c + 1#64) L6)
      (k7Meta.loopSArgs (c, c + 1#64, lane20Hi64 (L6 20), (L6 20).truncate 64) L5)
      none (k6Meta.exitSpills L6 ++ mkLaneSpillsFn b93b94L5ReadIdx L5) [] b93b94WrSlots
      (mkLaneSpillsFn b93OutK3Idx L6 ++ b93b94ZippedC16 L6) [] [] stack := ⟨by rfl_kernel⟩

private theorem b93_b94_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (hAlign : (ab 0).toNat % 16 = 0) (s0' s1' s2 s3 : KeccakState) {stack : List (BitVec 8)}
    (hLen : stack.length = 25440)
    (hSp6 : SpillsMatch stack (k6Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s0' s1' k)))
    (hSp5 : SpillsMatch stack (mkLaneSpills k5SavedIdx s2 s3))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b93b94WrSlots lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (mkLaneSpills k3SavedIdx s0' s1') →
      SpillsMatch stack' (b93b94ZippedC16 (fun k => KeccakNeonDefs.dualLane s0' s1' k)) →
      SpillsMatch stack' (k7Meta.loopSpills (fun k => KeccakNeonDefs.dualLane s2 s3 k)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 95
        ((k7Meta.loopSArgs (c, c + 1#64,
            lane20Hi64 (KeccakNeonDefs.dualLane s0' s1' 20),
            (KeccakNeonDefs.dualLane s0' s1' 20).truncate 64)
          (fun k => KeccakNeonDefs.dualLane s2 s3 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 93
      ((k6Meta.exitSArgs (c, c + 1#64) (fun k => KeccakNeonDefs.dualLane s0' s1' k)).map
        (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  have hIn16 : SpillsMatch stack (k6Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s0' s1' k) ++
      mkLaneSpills b93b94L5ReadIdx s2 s3) :=
    spillsMatch_append hSp6 fun _ hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact hSp5 _ (List.mem_map.mpr ⟨q, (by decide : ∀ x ∈ b93b94L5ReadIdx, x ∈ k5SavedIdx) q hq, rfl⟩)
  refine bufReaches_kgPath hAlign hLen (b93_b94_path_ok (ab 0) envCtx c _ _ stack)
    (fun _ _ h => nomatch h) hIn16 (cache8Match_nil _ _) (fun _ h => nomatch h) fun stack' hL' hP' hOut16 _ => ?_
  have ⟨hOutK3, hOutZip⟩ := spillsMatch_append_elim hOut16
  refine hCont stack' hL' hP' ?_ hOutZip ?_
  · have hCov : ∀ q ∈ k3SavedIdx, q ∈ b93OutK3Idx ∨ (q ∈ k6Meta.exitSpillIdx ∧ allDisjoint b93b94WrSlots q.1 16 = true) := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases hCov q hq with hNew | ⟨hOld, hD⟩
    · exact hOutK3 _ (List.mem_map.mpr ⟨q, hNew, rfl⟩)
    · have ⟨hF, hE⟩ := hSp6 _ (List.mem_map.mpr ⟨q, hOld, rfl⟩)
      exact ⟨hF, (hP' q.1 16 hD).trans hE⟩
  · intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have ⟨hF, hE⟩ := hSp5 _ (List.mem_map.mpr ⟨q, (by decide : ∀ x ∈ k7Meta.loopSpillIdx, x ∈ k5SavedIdx) q hq, rfl⟩)
    exact ⟨hF, (hP' q.1 16 ((by decide : ∀ x ∈ k7Meta.loopSpillIdx, allDisjoint b93b94WrSlots x.1 16 = true) q hq)).trans hE⟩

private def b99b100WrBoxes : List (Nat × Nat) :=
  [(23504, 672), (1664, 16), (1696, 16), (1888, 16)]

private def b99b100OutK5Idx : List (Nat × Nat) :=
  [(1664, 22), (1696, 17), (1888, 7)]

private def b99b100OutC16 (L6 L7 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  mkLaneSpillsFn b99b100OutK5Idx L7 ++
  squeeze168C16 23504 false L6 ++ squeeze168C16 23672 true L6 ++
  squeeze168C16 23840 false L7 ++ squeeze168C16 24008 true L7

private def b99b100OutC8 (L6 L7 : Nat → BitVec 128) : List (Nat × ExtVal) :=
  squeeze168C8 23504 false L6 ++ [(23832, .val (.int .w64 (lane20Hi64 (L6 20))))] ++
  squeeze168C8 23840 false L7 ++ squeeze168C8 24008 true L7

set_option maxRecDepth 2048 in
private theorem b99_b100_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c : BitVec 64) (L6 L7 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [none, none] 99 102
      (k7Meta.exitSArgs (c, c + 1#64, lane20Hi64 (L6 20), (L6 20).truncate 64) L7)
      (b102LaneSArgs c L7 0)
      none (b93b94ZippedC16 L6 ++ k7Meta.exitSpills L7) [] b99b100WrBoxes
      (b99b100OutC16 L6 L7) (b99b100OutC8 L6 L7) [] stack := ⟨by rfl_kernel⟩

private theorem b99_b100_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (hAlign : (ab 0).toNat % 16 = 0) (s0' s1' s2' s3' : KeccakState) {stack : List (BitVec 8)}
    (hLen : stack.length = 25440)
    (hZip : SpillsMatch stack (b93b94ZippedC16 (fun k => KeccakNeonDefs.dualLane s0' s1' k)))
    (hSp7 : SpillsMatch stack (k7Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s2' s3' k)))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b99b100WrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (mkLaneSpills b99b100OutK5Idx s2' s3') →
      (stack'.drop 23504).take 168 = keccakExtractRate 21 s0' →
      (stack'.drop 23672).take 168 = keccakExtractRate 21 s1' →
      (stack'.drop 23840).take 168 = keccakExtractRate 21 s2' →
      (stack'.drop 24008).take 168 = keccakExtractRate 21 s3' →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 102
        ((b102LaneSArgs c (fun k => KeccakNeonDefs.dualLane s2' s3' k) 0).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 99
      ((k7Meta.exitSArgs (c, c + 1#64,
          lane20Hi64 (KeccakNeonDefs.dualLane s0' s1' 20),
          (KeccakNeonDefs.dualLane s0' s1' 20).truncate 64)
        (fun k => KeccakNeonDefs.dualLane s2' s3' k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  refine bufReaches_kgPath hAlign hLen (b99_b100_path_ok (ab 0) envCtx c _ _ stack)
    (fun _ _ h => nomatch h) (spillsMatch_append hZip hSp7) (cache8Match_nil _ _) (fun _ h => nomatch h)
    fun stack' hL' hP' hOut16 hOut8 => ?_
  dsimp only [b99b100OutC16] at hOut16; dsimp only [b99b100OutC8] at hOut8
  have ⟨h16a, h16_24008⟩ := spillsMatch_append_elim hOut16
  have ⟨h16b, h16_23840⟩ := spillsMatch_append_elim h16a
  have ⟨h16c, h16_23672⟩ := spillsMatch_append_elim h16b
  have ⟨hOutK5, h16_23504⟩ := spillsMatch_append_elim h16c
  have ⟨h8a, h8_24008⟩ := cache8Match_append_elim hOut8
  have ⟨h8b, h8_23840⟩ := cache8Match_append_elim h8a
  have ⟨h8_23504, h8_23672⟩ := cache8Match_append_elim h8b
  have h8_23672' : Cache8Match (kgBasesFn (ab 0) envCtx) stack'
      (squeeze168C8 23672 true (fun k => KeccakNeonDefs.dualLane s0' s1' k)) := by
    simpa only [squeeze168C8, ite_true, ← lane20Hi64_eq_zext_trunc] using h8_23672
  exact hCont stack' hL' hP' hOutK5
    (slice168_lo_of_squeeze168 h16_23504 h8_23504) (slice168_hi_of_squeeze168 h16_23672 h8_23672')
    (slice168_lo_of_squeeze168 h16_23840 h8_23840) (slice168_hi_of_squeeze168 h16_24008 h8_24008)

private def b140ReadK3Idx : List (Nat × Nat) :=
  [(1056, 20), (1072, 0), (1088, 16), (1120, 10), (1136, 11), (1152, 8), (1184, 21),
   (1744, 17), (1776, 12), (1792, 18), (1984, 23), (2048, 1), (2112, 7), (2128, 13),
   (2144, 22), (2256, 9), (2304, 24), (2352, 2), (2368, 4)]

private def b140OutK5Idx : List (Nat × Nat) :=
  [(1104, 0), (1728, 18), (1856, 15), (1872, 16), (1904, 8), (1936, 11), (1952, 23), (2272, 24)]

private def b140WrBoxes : List (Nat × Nat) :=
  (25040, 32) :: b140OutK5Idx.map fun p => (p.1, 16)

private def clamp2InC16 (L6 L7 : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  mkLaneSpillsFn b140ReadK3Idx L6 ++ [(1664, L7 22)]

private theorem clamp2_path_T (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c w0 w1 w2 w3 : BitVec 64) (L6 L7 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some true] 140 88 (b140EntrySArgs c L7) (b88EntrySArgs c L6 L7)
      none (clamp2InC16 L6 L7) (cnt4C8 w0 w1 w2 w3) b140WrBoxes
      (mkLaneSpillsFn b140OutK5Idx L7)
      (cnt4C8 (kgClampBv w0) (kgClampBv w1) (kgClampBv w2) (kgClampBv w3))
      [(!((256#64).ule w3), true)] stack := ⟨by rfl_kernel⟩

private theorem clamp2_path_FT (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c w0 w1 w2 w3 : BitVec 64) (L6 L7 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some false, some true] 140 88 (b140EntrySArgs c L7) (b88EntrySArgs c L6 L7)
      none (clamp2InC16 L6 L7) (cnt4C8 w0 w1 w2 w3) b140WrBoxes
      (mkLaneSpillsFn b140OutK5Idx L7)
      (cnt4C8 (kgClampBv w0) (kgClampBv w1) (kgClampBv w2) (kgClampBv w3))
      [(!((256#64).ule w3), false), (!((256#64).ule w2), true)] stack := ⟨by rfl_kernel⟩

private theorem clamp2_path_FFT (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c w0 w1 w2 w3 : BitVec 64) (L6 L7 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some false, some false, some true] 140 88 (b140EntrySArgs c L7) (b88EntrySArgs c L6 L7)
      none (clamp2InC16 L6 L7) (cnt4C8 w0 w1 w2 w3) b140WrBoxes
      (mkLaneSpillsFn b140OutK5Idx L7)
      (cnt4C8 (kgClampBv w0) (kgClampBv w1) (kgClampBv w2) (kgClampBv w3))
      [(!((256#64).ule w3), false), (!((256#64).ule w2), false), (!((256#64).ule w1), true)] stack := ⟨by rfl_kernel⟩

private theorem clamp2_path_FFFT (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c w0 w1 w2 w3 : BitVec 64) (L6 L7 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some false, some false, some false, some true] 140 88 (b140EntrySArgs c L7) (b88EntrySArgs c L6 L7)
      none (clamp2InC16 L6 L7) (cnt4C8 w0 w1 w2 w3) b140WrBoxes
      (mkLaneSpillsFn b140OutK5Idx L7)
      (cnt4C8 (kgClampBv w0) (kgClampBv w1) (kgClampBv w2) (kgClampBv w3))
      [(!((256#64).ule w3), false), (!((256#64).ule w2), false), (!((256#64).ule w1), false), (!(kgClampCond w0), true)] stack := ⟨by rfl_kernel⟩

private theorem clamp2_path_FFFF (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c w0 w1 w2 w3 : BitVec 64) (L6 L7 : Nat → BitVec 128) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some false, some false, some false, some false] 140 144 (b140EntrySArgs c L7) (b144EntrySArgs c)
      none (clamp2InC16 L6 L7) (cnt4C8 w0 w1 w2 w3) b140WrBoxes
      (mkLaneSpillsFn b140OutK5Idx L7)
      (cnt4C8 (kgClampBv w0) (kgClampBv w1) (kgClampBv w2) (kgClampBv w3))
      [(!((256#64).ule w3), false), (!((256#64).ule w2), false), (!((256#64).ule w1), false), (!(kgClampCond w0), false)] stack := ⟨by rfl_kernel⟩

private theorem clamp2_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (hAlign : (ab 0).toNat % 16 = 0) (s0' s1' s2' s3' : KeccakState)
    {c0 c1 c2 c3 : List Nat} {d0 d1 d2 d3 : Nat} {hws0 hws1 hws2 hws3 : List (BitVec 16)} {stack : List (BitVec 8)}
    (hR0 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c0 d0 hws0)
    (hR1 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c1 d1 hws1)
    (hR2 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c2 d2 hws2)
    (hR3 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotRawInv c3 d3 hws3)
    (hLen : stack.length = 25440)
    (hSp6 : SpillsMatch stack (mkLaneSpills k3SavedIdx s0' s1'))
    (hSp7Exit : SpillsMatch stack (k7Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s2' s3' k)))
    (hSp7Sq : SpillsMatch stack (mkLaneSpills b99b100OutK5Idx s2' s3'))
    (hC0 : (stack.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d0))
    (hC1 : (stack.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d1))
    (hC2 : (stack.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d2))
    (hC3 : (stack.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d3))
    (hDone : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b140WrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c0 256 hws0 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c1 256 hws1 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c2 256 hws2 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c3 256 hws3 →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 144
        ((b144EntrySArgs c).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem)
    (hMore : ∀ stack', stack'.length = 25440 →
      (∀ lo n, allDisjoint b140WrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d0 < 256 ∨
       LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d1 < 256 ∨
       LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d2 < 256 ∨
       LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d3 < 256) →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c0
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d0) hws0 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d1) hws1 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c2
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d2) hws2 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv c3
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d3) hws3 →
      SpillsMatch stack' (mkLaneSpills k3SavedIdx s0' s1') →
      SpillsMatch stack' (mkLaneSpills k5RefillInIdx s2' s3') →
      (stack'.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d0)) →
      (stack'.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d1)) →
      (stack'.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d2)) →
      (stack'.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d3)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 88
        ((b88EntrySArgs c (fun k => KeccakNeonDefs.dualLane s0' s1' k) (fun k => KeccakNeonDefs.dualLane s2' s3' k)).map
          (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 140
      ((b140EntrySArgs c (fun k => KeccakNeonDefs.dualLane s2' s3' k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  have hLe0 : d0 ≤ 271 := by rcases hR0.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  have hLe1 : d1 ≤ 271 := by rcases hR1.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  have hLe2 : d2 ≤ 271 := by rcases hR2.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  have hLe3 : d3 ≤ 271 := by rcases hR3.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  have hIn16 : SpillsMatch stack (clamp2InC16 (fun k => KeccakNeonDefs.dualLane s0' s1' k) (fun k => KeccakNeonDefs.dualLane s2' s3' k)) :=
    spillsMatch_append
      (fun _ hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hSp6 _ (List.mem_map.mpr ⟨q, (by decide : ∀ x ∈ b140ReadK3Idx, x ∈ k3SavedIdx) q hq, rfl⟩))
      (fun _ hp => by simp only [List.mem_singleton] at hp; subst hp; exact hSp7Sq _ (by simp [mkLaneSpills, mkLaneSpillsFn, b99b100OutK5Idx]))
  have hIn8 := cache8Match_cnt4 (ab 0) envCtx hC0 hC1 hC2 hC3
  have hClLt : ∀ d, d < 256 → LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d < 256 := by
    intro d hd; simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled]; split <;> omega
  have hMkMore : ∀ (_hOr : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d0 < 256 ∨
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d1 < 256 ∨
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d2 < 256 ∨
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d3 < 256)
      (stack' : List (BitVec 8)), stack'.length = 25440 →
      (∀ lo n, allDisjoint b140WrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (mkLaneSpills b140OutK5Idx s2' s3') →
      Cache8Match (kgBasesFn (ab 0) envCtx) stack'
        (cnt4C8 (kgClampBv (BitVec.ofNat 64 d0)) (kgClampBv (BitVec.ofNat 64 d1))
          (kgClampBv (BitVec.ofNat 64 d2)) (kgClampBv (BitVec.ofNat 64 d3))) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 88
        ((b88EntrySArgs c (fun k => KeccakNeonDefs.dualLane s0' s1' k) (fun k => KeccakNeonDefs.dualLane s2' s3' k)).map
          (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem := by
    intro hOr stack' hL' hP' hOut16 hOut8
    have hK3' : SpillsMatch stack' (mkLaneSpills k3SavedIdx s0' s1') :=
      spillsMatch_preserved hP' (fun _ hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (by decide : ∀ x ∈ k3SavedIdx, allDisjoint b140WrBoxes x.1 16 = true) q hq) hSp6
    have hK5' : SpillsMatch stack' (mkLaneSpills k5RefillInIdx s2' s3') := by
      have hCov : ∀ q ∈ k5RefillInIdx, q ∈ b140OutK5Idx ∨
          (q ∈ k7Meta.exitSpillIdx ∧ allDisjoint b140WrBoxes q.1 16 = true) ∨
          (q ∈ b99b100OutK5Idx ∧ allDisjoint b140WrBoxes q.1 16 = true) := by decide
      intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases hCov q hq with hNew | ⟨hE7, hD⟩ | ⟨hSq, hD⟩
      · exact hOut16 _ (List.mem_map.mpr ⟨q, hNew, rfl⟩)
      · have ⟨hF, hE⟩ := hSp7Exit _ (List.mem_map.mpr ⟨q, hE7, rfl⟩); exact ⟨hF, (hP' q.1 16 hD).trans hE⟩
      · have ⟨hF, hE⟩ := hSp7Sq _ (List.mem_map.mpr ⟨q, hSq, rfl⟩); exact ⟨hF, (hP' q.1 16 hD).trans hE⟩
    have ⟨hc0, hc1, hc2, hc3⟩ := cnt4_of_cache8Match hOut8
    rw [kgClampBv_ofNat d0 hLe0] at hc0; rw [kgClampBv_ofNat d1 hLe1] at hc1
    rw [kgClampBv_ofNat d2 hLe2] at hc2; rw [kgClampBv_ofNat d3 hLe3] at hc3
    exact hMore stack' hL' hP' hOr hR0.clamp hR1.clamp hR2.clamp hR3.clamp hK3' hK5' hc0 hc1 hc2 hc3
  let L6 := fun k => KeccakNeonDefs.dualLane s0' s1' k
  let L7 := fun k => KeccakNeonDefs.dualLane s2' s3' k
  let w0 := BitVec.ofNat 64 d0; let w1 := BitVec.ofNat 64 d1
  let w2 := BitVec.ofNat 64 d2; let w3 := BitVec.ofNat 64 d3
  by_cases h3 : d3 < 256
  · exact bufReaches_kgPath hAlign hLen (clamp2_path_T (ab 0) envCtx c w0 w1 w2 w3 L6 L7 stack)
      (fun _ _ h => nomatch h) hIn16 hIn8
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; simp [w3, not_ule256_ofNat d3 hLe3, h3])
      (hMkMore (Or.inr (Or.inr (Or.inr (hClLt d3 h3)))))
  · by_cases h2 : d2 < 256
    · exact bufReaches_kgPath hAlign hLen (clamp2_path_FT (ab 0) envCtx c w0 w1 w2 w3 L6 L7 stack)
        (fun _ _ h => nomatch h) hIn16 hIn8
        (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp [w2, w3, not_ule256_ofNat, hLe2, hLe3, h2, h3])
        (hMkMore (Or.inr (Or.inr (Or.inl (hClLt d2 h2)))))
    · by_cases h1 : d1 < 256
      · exact bufReaches_kgPath hAlign hLen (clamp2_path_FFT (ab 0) envCtx c w0 w1 w2 w3 L6 L7 stack)
          (fun _ _ h => nomatch h) hIn16 hIn8
          (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> simp [w1, w2, w3, not_ule256_ofNat, hLe1, hLe2, hLe3, h1, h2, h3])
          (hMkMore (Or.inr (Or.inl (hClLt d1 h1))))
      · by_cases h0 : d0 < 256
        · exact bufReaches_kgPath hAlign hLen (clamp2_path_FFFT (ab 0) envCtx c w0 w1 w2 w3 L6 L7 stack)
            (fun _ _ h => nomatch h) hIn16 hIn8
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp [w0, w1, w2, w3, not_ule256_ofNat, kgClampCond_ofNat, hLe0, hLe1, hLe2, hLe3, h1, h2, h3, show ¬ 256 ≤ d0 by omega])
            (hMkMore (Or.inl (hClLt d0 h0)))
        · refine bufReaches_kgPath hAlign hLen (clamp2_path_FFFF (ab 0) envCtx c w0 w1 w2 w3 L6 L7 stack)
            (fun _ _ h => nomatch h) hIn16 hIn8
            (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp [w0, w1, w2, w3, not_ule256_ofNat, kgClampCond_ofNat, hLe0, hLe1, hLe2, hLe3, h1, h2, h3, show 256 ≤ d0 by omega])
            fun stack' hL' hP' _ _ => ?_
          have hEq : ∀ d, ¬ d < 256 → LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled d = 256 := by
            intro d hd; simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.clampSampled]; omega
          exact hDone stack' hL' hP'
            (hEq d0 h0 ▸ hR0.clamp) (hEq d1 h1 ▸ hR1.clamp) (hEq d2 h2 ▸ hR2.clamp) (hEq d3 h3 ▸ hR3.clamp)

/-! ### 6C. Refill Loop (`b88 → b144`) via `KyberKeyGenSampleBase.col4_extra_budget_exists` -/

private def refillWrBoxes : List (Nat × Nat) :=
  [(1040, 3520), (23504, 672), (25040, 32)]

private theorem refill_iter_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (hAlign : (ab 0).toNat % 16 = 0)
    {seed0 seed1 seed2 seed3 : List (BitVec 8)} (extra : Nat)
    {d0 d1 d2 d3 : Nat} {hws0 hws1 hws2 hws3 : List (BitVec 16)} {stack : List (BitVec 8)}
    (hCl0 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks seed0 (extra + 3))) d0 hws0)
    (hCl1 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks seed1 (extra + 3))) d1 hws1)
    (hCl2 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks seed2 (extra + 3))) d2 hws2)
    (hCl3 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks seed3 (extra + 3))) d3 hws3)
    (hLen : stack.length = 25440)
    (hSp3 : SpillsMatch stack (mkLaneSpills k3SavedIdx
      (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed0))
      (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed1))))
    (hSp5 : SpillsMatch stack (mkLaneSpills k5RefillInIdx
      (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed2))
      (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed3))))
    (hP0 : (stack.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws0)
    (hP1 : (stack.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1)
    (hP2 : (stack.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws2)
    (hP3 : (stack.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws3)
    (hC0 : (stack.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d0))
    (hC1 : (stack.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d1))
    (hC2 : (stack.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d2))
    (hC3 : (stack.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d3))
    (hDone : ∀ (hws0' hws1' hws2' hws3' : List (BitVec 16)) (stack' : List (BitVec 8)),
      stack'.length = 25440 →
      (∀ lo n, allDisjoint refillWrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
        (parseRej12Candidates (shake128FirstBlocks seed0 (extra + 4))) 256 hws0' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
        (parseRej12Candidates (shake128FirstBlocks seed1 (extra + 4))) 256 hws1' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
        (parseRej12Candidates (shake128FirstBlocks seed2 (extra + 4))) 256 hws2' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
        (parseRej12Candidates (shake128FirstBlocks seed3 (extra + 4))) 256 hws3' →
      (stack'.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws0' →
      (stack'.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1' →
      (stack'.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws2' →
      (stack'.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws3' →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 144
        ((b144EntrySArgs c).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem)
    (hMore : ∀ (d0' d1' d2' d3' : Nat) (hws0' hws1' hws2' hws3' : List (BitVec 16)) (stack' : List (BitVec 8)),
      stack'.length = 25440 →
      (∀ lo n, allDisjoint refillWrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      (d0' < 256 ∨ d1' < 256 ∨ d2' < 256 ∨ d3' < 256) →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
        (parseRej12Candidates (shake128FirstBlocks seed0 (extra + 4))) d0' hws0' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
        (parseRej12Candidates (shake128FirstBlocks seed1 (extra + 4))) d1' hws1' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
        (parseRej12Candidates (shake128FirstBlocks seed2 (extra + 4))) d2' hws2' →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
        (parseRej12Candidates (shake128FirstBlocks seed3 (extra + 4))) d3' hws3' →
      SpillsMatch stack' (mkLaneSpills k3SavedIdx
        (keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed0))
        (keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed1))) →
      SpillsMatch stack' (mkLaneSpills k5RefillInIdx
        (keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed2))
        (keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed3))) →
      (stack'.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws0' →
      (stack'.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1' →
      (stack'.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws2' →
      (stack'.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws3' →
      (stack'.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d0') →
      (stack'.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d1') →
      (stack'.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d2') →
      (stack'.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d3') →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 88
        ((b88EntrySArgs c
          (fun k => KeccakNeonDefs.dualLane
            (keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed0))
            (keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed1)) k)
          (fun k => KeccakNeonDefs.dualLane
            (keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed2))
            (keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed3)) k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 88
      ((b88EntrySArgs c
        (fun k => KeccakNeonDefs.dualLane
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed0))
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed1)) k)
        (fun k => KeccakNeonDefs.dualLane
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed2))
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed3)) k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  set s0 := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed0)
  set s1 := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed1)
  set s2 := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed2)
  set s3 := keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed3)
  have hPerm0 : keccakF1600 s0 = keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed0) :=
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.keccakPermuteN_succ_right (extra + 2) _).symm
  have hPerm1 : keccakF1600 s1 = keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed1) :=
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.keccakPermuteN_succ_right (extra + 2) _).symm
  have hPerm2 : keccakF1600 s2 = keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed2) :=
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.keccakPermuteN_succ_right (extra + 2) _).symm
  have hPerm3 : keccakF1600 s3 = keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 seed3) :=
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.keccakPermuteN_succ_right (extra + 2) _).symm
  -- 1. b88 -> b89
  refine b88_bufReaches c hAlign s0 s1 s2 s3 hLen hSp3 hSp5 fun st1 hL1 hPr1 hK6Sp1 hK5Sp1 => ?_
  -- 2. k6 (b89 -> b93)
  refine k6_bufReaches c (c + 1#64) s0 s1 st1 hL1 hK6Sp1 fun st2 hL2 hPr2 hK6Ex2 => ?_
  have hK5Sp2 : SpillsMatch st2 (mkLaneSpills k5SavedIdx s2 s3) :=
    spillsMatch_preserved hPr2 (fun _ hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (by decide : ∀ x ∈ k5SavedIdx, allDisjoint k6Meta.wrSlots x.1 16 = true) q hq) hK5Sp1
  -- 3. b93..b94 -> b95
  refine b93_b94_bufReaches c hAlign (keccakF1600 s0) (keccakF1600 s1) s2 s3 hL2 hK6Ex2 hK5Sp2 fun st3 hL3 hPr3 hK3Sp3 hZip3 hK7Sp3 => ?_
  -- 4. k7 (b95 -> b99)
  refine k7_bufReaches c (c + 1#64)
    (lane20Hi64 (KeccakNeonDefs.dualLane (keccakF1600 s0) (keccakF1600 s1) 20))
    ((KeccakNeonDefs.dualLane (keccakF1600 s0) (keccakF1600 s1) 20).truncate 64)
    s2 s3 st3 hL3 hK7Sp3 fun st4 hL4 hPr4 hK7Ex4 => ?_
  have hZip4 : SpillsMatch st4 (b93b94ZippedC16 (fun k => KeccakNeonDefs.dualLane (keccakF1600 s0) (keccakF1600 s1) k)) :=
    spillsMatch_preserved hPr4 (fun p hp => by
      simp only [b93b94ZippedC16, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)) hZip3
  -- 5. b99..b100 -> b102
  refine b99_b100_bufReaches c hAlign (keccakF1600 s0) (keccakF1600 s1) (keccakF1600 s2) (keccakF1600 s3)
    hL4 hZip4 hK7Ex4 fun st5 hL5 hPr5 hSqK5_5 hB0 hB1 hB2 hB3 => ?_
  have hPres05 : ∀ lo n, allDisjoint b88WrSlots lo n = true → allDisjoint k6Meta.wrSlots lo n = true →
      allDisjoint b93b94WrSlots lo n = true → allDisjoint k7Meta.wrSlots lo n = true →
      allDisjoint b99b100WrBoxes lo n = true → (st5.drop lo).take n = (stack.drop lo).take n :=
    fun lo n d1 d2 d3 d4 d5 => (hPr5 lo n d5).trans ((hPr4 lo n d4).trans ((hPr3 lo n d3).trans ((hPr2 lo n d2).trans (hPr1 lo n d1))))
  -- 6. rej2 (b102 -> b140)
  refine rej2_bufReaches c (fun k => KeccakNeonDefs.dualLane (keccakF1600 s2) (keccakF1600 s3) k)
    hCl0 hCl1 hCl2 hCl3 hL5
    ((hPres05 2384 544 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hP0)
    ((hPres05 2928 544 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hP1)
    ((hPres05 3472 544 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hP2)
    ((hPres05 4016 544 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hP3)
    ((hPres05 25040 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC0)
    ((hPres05 25048 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC1)
    ((hPres05 25056 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC2)
    ((hPres05 25064 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC3)
    (by rw [← hB0]; simp [hL5]) (by rw [← hB1]; simp [hL5]) (by rw [← hB2]; simp [hL5]) (by rw [← hB3]; simp [hL5])
    hB0 hB1 hB2 hB3 fun d0' d1' d2' d3' hws0' hws1' hws2' hws3' st6 hR0 hR1 hR2 hR3 hL6
      hP0_6 hP1_6 hP2_6 hP3_6 hC0_6 hC1_6 hC2_6 hC3_6 hD6 => ?_
  have hStepBlk : ∀ (sd : List (BitVec 8)) (s : KeccakState),
      keccakF1600 s = keccakPermuteN (extra + 3) (keccakAbsorb 21 0x1f#8 sd) →
      parseRej12Candidates (shake128FirstBlocks sd (extra + 3)) ++
        parseRej12Candidates (keccakExtractRate 21 (keccakF1600 s)) =
      parseRej12Candidates (shake128FirstBlocks sd (extra + 4)) := by
    intro sd s hEq; rw [hEq, ← SampleNttLoopDefs.shake128BlockAt_eq_extract,
      ← LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.parseRej12Candidates_shake128FirstBlocks_succ]
  rw [hStepBlk seed0 s0 hPerm0] at hR0; rw [hStepBlk seed1 s1 hPerm1] at hR1
  rw [hStepBlk seed2 s2 hPerm2] at hR2; rw [hStepBlk seed3 s3 hPerm3] at hR3
  have hK3_6 : SpillsMatch st6 (mkLaneSpills k3SavedIdx (keccakF1600 s0) (keccakF1600 s1)) := by
    have hD : ∀ q ∈ k3SavedIdx, allDisjoint k7Meta.wrSlots q.1 16 = true ∧ allDisjoint b99b100WrBoxes q.1 16 = true ∧
        kgDisjointRange q.1 16 2384 2176 = true ∧ kgDisjointRange q.1 16 25040 32 = true := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have ⟨d1, d2, d3, d4⟩ := hD q hq
    have ⟨hF, hE⟩ := hK3Sp3 _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact ⟨hF, (hD6 q.1 16 d3 d4).trans ((hPr5 q.1 16 d2).trans ((hPr4 q.1 16 d1).trans hE))⟩
  have hK7Ex_6 : SpillsMatch st6 (k7Meta.exitSpills (fun k => KeccakNeonDefs.dualLane (keccakF1600 s2) (keccakF1600 s3) k)) := by
    have hD : ∀ q ∈ k7Meta.exitSpillIdx, allDisjoint b99b100WrBoxes q.1 16 = true ∧
        kgDisjointRange q.1 16 2384 2176 = true ∧ kgDisjointRange q.1 16 25040 32 = true := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have ⟨d1, d2, d3⟩ := hD q hq
    have ⟨hF, hE⟩ := hK7Ex4 _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact ⟨hF, (hD6 q.1 16 d2 d3).trans ((hPr5 q.1 16 d1).trans hE)⟩
  have hSqK5_6 : SpillsMatch st6 (mkLaneSpills b99b100OutK5Idx (keccakF1600 s2) (keccakF1600 s3)) := by
    have hD : ∀ q ∈ b99b100OutK5Idx, kgDisjointRange q.1 16 2384 2176 = true ∧ kgDisjointRange q.1 16 25040 32 = true := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have ⟨d1, d2⟩ := hD q hq
    have ⟨hF, hE⟩ := hSqK5_5 _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact ⟨hF, (hD6 q.1 16 d1 d2).trans hE⟩
  -- 7. clamp2 (b140..b143 -> b144 / b88)
  have hAllPres : ∀ (st7 : List (BitVec 8)),
      (∀ lo n, allDisjoint b140WrBoxes lo n = true → (st7.drop lo).take n = (st6.drop lo).take n) →
      ∀ lo n, allDisjoint refillWrBoxes lo n = true → (st7.drop lo).take n = (stack.drop lo).take n := by
    intro st7 hP7 lo n hR
    have hD_rej := allDisjoint_of_clobInBoxes (by decide : clobInBoxes [(2384, 2176), (25040, 32)] refillWrBoxes = true) hR
    simp only [allDisjoint, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hD_rej
    exact (hP7 lo n (allDisjoint_of_clobInBoxes (by decide) hR)).trans
      ((hD6 lo n hD_rej.1 hD_rej.2).trans
        (hPres05 lo n
          (allDisjoint_of_clobInBoxes (by decide) hR) (allDisjoint_of_clobInBoxes (by decide) hR)
          (allDisjoint_of_clobInBoxes (by decide) hR) (allDisjoint_of_clobInBoxes (by decide) hR)
          (allDisjoint_of_clobInBoxes (by decide) hR)))
  refine clamp2_bufReaches c hAlign (keccakF1600 s0) (keccakF1600 s1) (keccakF1600 s2) (keccakF1600 s3)
    hR0 hR1 hR2 hR3 hL6 hK3_6 hK7Ex_6 hSqK5_6 hC0_6 hC1_6 hC2_6 hC3_6 ?_ ?_
  · intro st7 hL7 hP7 hCl0' hCl1' hCl2' hCl3'
    exact hDone hws0' hws1' hws2' hws3' st7 hL7 (hAllPres st7 hP7) hCl0' hCl1' hCl2' hCl3'
      ((hP7 2384 544 (by decide)).trans hP0_6) ((hP7 2928 544 (by decide)).trans hP1_6)
      ((hP7 3472 544 (by decide)).trans hP2_6) ((hP7 4016 544 (by decide)).trans hP3_6)
  · intro st7 hL7 hP7 hOr hCl0' hCl1' hCl2' hCl3' hK3' hK5' hC0' hC1' hC2' hC3'
    rw [hPerm0, hPerm1] at hK3' ⊢; rw [hPerm2, hPerm3] at hK5' ⊢
    exact hMore _ _ _ _ hws0' hws1' hws2' hws3' st7 hL7 (hAllPres st7 hP7) hOr
      hCl0' hCl1' hCl2' hCl3' hK3' hK5'
      ((hP7 2384 544 (by decide)).trans hP0_6) ((hP7 2928 544 (by decide)).trans hP1_6)
      ((hP7 3472 544 (by decide)).trans hP2_6) ((hP7 4016 544 (by decide)).trans hP3_6)
      hC0' hC1' hC2' hC3'

private theorem refill_loop_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (hAlign : (ab 0).toNat % 16 = 0)
    {seed0 seed1 seed2 seed3 : List (BitVec 8)} {W : Nat}
    (hW0 : 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed0 (W + 3))).length)
    (hW1 : 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed1 (W + 3))).length)
    (hW2 : 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed2 (W + 3))).length)
    (hW3 : 256 ≤ (parseRej12Candidates (shake128FirstBlocks seed3 (W + 3))).length) :
    ∀ (rem extra : Nat), extra + rem = W →
      ∀ (d0 d1 d2 d3 : Nat) (hws0 hws1 hws2 hws3 : List (BitVec 16)) (stack : List (BitVec 8)),
        (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) →
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
          (parseRej12Candidates (shake128FirstBlocks seed0 (extra + 3))) d0 hws0 →
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
          (parseRej12Candidates (shake128FirstBlocks seed1 (extra + 3))) d1 hws1 →
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
          (parseRej12Candidates (shake128FirstBlocks seed2 (extra + 3))) d2 hws2 →
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
          (parseRej12Candidates (shake128FirstBlocks seed3 (extra + 3))) d3 hws3 →
        stack.length = 25440 →
        SpillsMatch stack (mkLaneSpills k3SavedIdx
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed0))
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed1))) →
        SpillsMatch stack (mkLaneSpills k5RefillInIdx
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed2))
          (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed3))) →
        (stack.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws0 →
        (stack.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1 →
        (stack.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws2 →
        (stack.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws3 →
        (stack.drop 25040).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d0) →
        (stack.drop 25048).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d1) →
        (stack.drop 25056).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d2) →
        (stack.drop 25064).take 8 = Arm64.leBytes64 (BitVec.ofNat 64 d3) →
        (∀ (extra' : Nat) (hws0' hws1' hws2' hws3' : List (BitVec 16)) (stack' : List (BitVec 8)),
          stack'.length = 25440 →
          (∀ lo n, allDisjoint refillWrBoxes lo n = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
          LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
            (parseRej12Candidates (shake128FirstBlocks seed0 (extra' + 3))) 256 hws0' →
          LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
            (parseRej12Candidates (shake128FirstBlocks seed1 (extra' + 3))) 256 hws1' →
          LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
            (parseRej12Candidates (shake128FirstBlocks seed2 (extra' + 3))) 256 hws2' →
          LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
            (parseRej12Candidates (shake128FirstBlocks seed3 (extra' + 3))) 256 hws3' →
          (stack'.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws0' →
          (stack'.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws1' →
          (stack'.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws2' →
          (stack'.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws3' →
          BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 144
            ((b144EntrySArgs c).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
            rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) →
        BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 88
          ((b88EntrySArgs c
            (fun k => KeccakNeonDefs.dualLane
              (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed0))
              (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed1)) k)
            (fun k => KeccakNeonDefs.dualLane
              (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed2))
              (keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 seed3)) k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
          rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem
  | 0, extra, hSum, _, _, _, _, _, _, _, _, _, hOr, hCl0, hCl1, hCl2, hCl3, _, _, _, _, _, _, _, _, _, _, _, _ => by
      have hEq : extra = W := by omega
      subst hEq; exfalso
      rcases hOr with h0 | h1 | h2 | h3
      · exact absurd (hCl0.lt256_iff.mp h0) (by omega)
      · exact absurd (hCl1.lt256_iff.mp h1) (by omega)
      · exact absurd (hCl2.lt256_iff.mp h2) (by omega)
      · exact absurd (hCl3.lt256_iff.mp h3) (by omega)
  | rem' + 1, extra, hSum, d0, d1, d2, d3, hws0, hws1, hws2, hws3, stack, _, hCl0, hCl1, hCl2, hCl3,
      hLen, hSp3, hSp5, hP0, hP1, hP2, hP3, hC0, hC1, hC2, hC3, hCont => by
      refine refill_iter_bufReaches c hAlign extra hCl0 hCl1 hCl2 hCl3 hLen hSp3 hSp5 hP0 hP1 hP2 hP3 hC0 hC1 hC2 hC3
        (fun hws0' hws1' hws2' hws3' st1 hL1 hP1 => hCont (extra + 1) hws0' hws1' hws2' hws3' st1 hL1 hP1)
        fun d0' d1' d2' d3' hws0' hws1' hws2' hws3' st1 hL1 hP1 hOr' hCl0' hCl1' hCl2' hCl3'
          hSp3' hSp5' hP0' hP1' hP2' hP3' hC0' hC1' hC2' hC3' =>
        refill_loop_bufReaches c hAlign hW0 hW1 hW2 hW3 rem' (extra + 1) (by omega)
          d0' d1' d2' d3' hws0' hws1' hws2' hws3' st1 hOr' hCl0' hCl1' hCl2' hCl3' hL1 hSp3' hSp5'
          hP0' hP1' hP2' hP3' hC0' hC1' hC2' hC3'
          fun ex2 hw0 hw1 hw2 hw3 st2 hL2 hP2 =>
            hCont ex2 hw0 hw1 hw2 hw3 st2 hL2 (fun lo n hR => (hP2 lo n hR).trans (hP1 lo n hR))

/-! ## 7. Compaction (`b144..b148 → b149`), Writeback (`b149..b152 → b3`), & Latch (`b3 → b4 / b153`) -/

/-! ### 7A. Compaction (`b144..b148 → b149`) -/

private def compactOutC16 (f : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  (List.range 4).flatMap fun r =>
    (List.range 32).map fun j => (2400 + 512 * r + 16 * j, f ((2384 + 544 * r) / 16 + j))

private def b149EntrySArgsRaw (c lo64 hi64 : BitVec 64) : List ExtVal :=
  [ .val (.int .w64 (c + 1#64)), .ptr 0 2384, .ptr 2 0, .val (.int .w64 hi64),
    .ptr 0 25040, .ptr 0 23768, .ptr 0 25504, .val (.int .w64 544#64),
    .val (.int .w64 lo64), .val (.int .w64 c) ]

private theorem kgCst7Vec_val : kgCst7Vec = 0x00000000000000040000000000000000#128 := by decide
private theorem kgCst7Vec_lo : kgCst7Vec.extractLsb' 0 64 = 0#64 := by rw [kgCst7Vec_val]; rfl
private theorem kgCst7Vec_hi : kgCst7Vec.extractLsb' 64 64 = 4#64 := by rw [kgCst7Vec_val]; rfl

private def addCst7Halves (eb : ExtBuf) : ExtBuf :=
  { eb with slots := (2384, .w64, .val (.int .w64 0#64)) :: (2392, .w64, .val (.int .w64 4#64)) :: eb.slots }

private theorem extBuf_addCst7Halves_matches {bases : Nat → BitVec 64} {eb : ExtBuf} {c : BufCell}
    (hM : eb.Matches bases c) (hSlot : lookupSlot 2384 .w128 eb.slots = some (.val (.v128 kgCst7Vec))) :
    (addCst7Halves eb).Matches bases c := by
  rcases hM with ⟨bs, rfl, hL, hB, hCb, hCh, hSl⟩
  have ⟨hFit, hSl16⟩ := ExtBuf.Matches.get_slot128 ⟨bs, rfl, hL, hB, hCb, hCh, hSl⟩ hSlot
  have hEq16 : (bs.drop 2384).take 16 = Val.encodeLE .w64 (.int .w64 0#64) ++ Val.encodeLE .w64 (.int .w64 4#64) := by
    rw [hSl16, kgCst7Vec_val]; decide
  have hLo : (bs.drop 2384).take 8 = Val.encodeLE .w64 (.int .w64 0#64) := by
    have h := congrArg (List.take 8) hEq16
    have hL8 : (Val.encodeLE .w64 (.int .w64 0#64)).length = 8 := rfl
    simpa [List.take_take, List.take_append_of_le_length, hL8] using h
  have hHi : (bs.drop 2392).take 8 = Val.encodeLE .w64 (.int .w64 4#64) := by
    have h := congrArg (List.drop 8) hEq16
    simpa [List.drop_take, List.drop_drop, show (Val.encodeLE .w64 (.int .w64 0#64)).length = 8 from rfl] using h
  refine ⟨bs, rfl, hL, hB, hCb, hCh, fun off w ev hMem => ?_⟩
  rcases List.mem_cons.mp hMem with hEq | hMem
  · cases hEq; exact ⟨by dsimp [addCst7Halves, MemW.bytes]; omega, by simp only [ExtVal.Matches, MemW.bytes, hLo]; exact Val.decodeLE_encodeLE .w64 rfl⟩
  · rcases List.mem_cons.mp hMem with hEq | hMem
    · cases hEq; exact ⟨by dsimp [addCst7Halves, MemW.bytes]; omega, by simp only [ExtVal.Matches, MemW.bytes, hHi]; exact Val.decodeLE_encodeLE .w64 rfl⟩
    · exact hSl off w ev hMem

private def addCst7HalvesFast (fb : KgFastBuf) : KgFastBuf :=
  let sl1 := kgTrieStore 2384 .w64 (.val (.int .w64 0#64)) fb.slots
  let sl2 := kgTrieStore 2392 .w64 (.val (.int .w64 4#64)) sl1
  { fb with slots := sl2 }

private def addCst7HalvesClean (eb : ExtBuf) : ExtBuf :=
  let s1 := (2384, MemW.w64, ExtVal.val (.int .w64 0#64)) :: MlKemV5SymEngine.dropOverlapSlots 2384 8 eb.slots
  let s2 := (2392, MemW.w64, ExtVal.val (.int .w64 4#64)) :: MlKemV5SymEngine.dropOverlapSlots 2392 8 s1
  { eb with slots := s2 }

private theorem extBuf_addCst7HalvesClean_matches {bases : Nat → BitVec 64} {eb : ExtBuf} {c : BufCell}
    (hM : eb.Matches bases c) (hSlot : lookupSlot 2384 .w128 eb.slots = some (.val (.v128 kgCst7Vec))) :
    (addCst7HalvesClean eb).Matches bases c := by
  have hOrig := extBuf_addCst7Halves_matches hM hSlot
  rcases hOrig with ⟨bs, hC, hL, hB, hCb, hCh, hSl⟩
  refine ⟨bs, hC, hL, hB, hCb, hCh, fun off w ev hMem => ?_⟩
  rcases List.mem_cons.mp hMem with h1 | hR1
  · cases h1; exact hSl 2392 .w64 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · have hIn1 := ((kg_mem_dropOverlapSlots 2392 8 _ (off, w, ev)).mp hR1).1
    rcases List.mem_cons.mp hIn1 with h2 | hR2
    · cases h2; exact hSl 2384 .w64 _ List.mem_cons_self
    · exact hSl off w ev (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((kg_mem_dropOverlapSlots 2384 8 _ (off, w, ev)).mp hR2).1))

private def compactEval (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c : BitVec 64) (f : Nat → BitVec 128) (stack : List (BitVec 8)) :=
  match mkKgFastBuf ab0 (some f) [(64, kgCst7Vec)] [] stack with
  | none => none
  | some fb0 =>
      match mlkemV5KyberKg_l1.blocks[144]?, mlkemV5KyberKg_l1.blocks[145]? with
      | some blk144, some blk145 =>
          match stepKgFastBr kgExtCfg kgSymMap kgAllocaMap blk144 (b144EntrySArgs c) fb0 (kgRoExtBufs envCtx) with
          | some (b145, s145, fb145) =>
              if b145 == 145 then
                match stepKgFastOps kgExtCfg kgSymMap kgAllocaMap (blk145.ops.take 118) (KGChunkEnv.ofArgs s145) fb145 (kgRoExtBufs envCtx) with
                | some (fe145a, fb145a) =>
                    match stepKgFastOps kgExtCfg kgSymMap kgAllocaMap (blk145.ops.drop 118) fe145a (addCst7HalvesFast fb145a) (kgRoExtBufs envCtx) with
                    | some (fe145b, fb145b) =>
                        match blk145.term with
                        | .br nb146 argVs =>
                            if nb146 == 146 then
                              let s146 := forceExtValList (argVs.map (kgEnvGetFE fe145b))
                              match runKgFastPath [none, none, some false] 146 s146 fb145b (kgRoExtBufs envCtx) with
                              | some (bEnd, sEnd, fbEnd, conds) =>
                                  some (kgTrieLookup 2384 .w128 fb145a.slots,
                                    bEnd, sEnd, kgRoExtBufs envCtx, fbEnd.base, fbEnd.len, fbEnd.dq, fbEnd.constBytes,
                                    clobInBoxes fbEnd.clobbered [(2384, 2072)],
                                    (compactOutC16 f).map (fun (p : Nat × BitVec 128) => kgTrieLookup p.1 .w128 fbEnd.slots),
                                    conds)
                              | none => none
                            else none
                        | _ => none
                    | none => none
                | none => none
              else none
          | none => none
      | _, _ => none

set_option maxRecDepth 4096 in
private theorem compact_path_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (c : BitVec 64) (f : Nat → BitVec 128) (stack : List (BitVec 8)) :
    compactEval ab0 envCtx c f stack =
    some (some (.val (.v128 kgCst7Vec)),
      149, b149EntrySArgsRaw c 0#64 4#64, kgRoExtBufs envCtx,
      ab0, 25440, .full, some stack, true,
      (compactOutC16 f).map (fun p => some (.val (.v128 p.2))),
      [(.val (.bool false), false)]) := by rfl_kernel

private theorem slice512_eq_of_chunks16 {stack stack' : List (BitVec 8)} {dst src : Nat}
    (hL : stack.length = 25440) (hL' : stack'.length = 25440)
    (hDst : dst + 512 ≤ 25440) (hSrc : src + 512 ≤ 25440) (hSrc16 : src % 16 = 0)
    (hChunks : ∀ j, j < 32 →
      (stack'.drop (dst + 16 * j)).take 16 =
        Val.encodeLE .w128 (.v128 (word128OfBytesLE stack (16 * (src / 16 + j))))) :
    (stack'.drop dst).take 512 = (stack.drop src).take 512 := by
  apply List.ext_getElem (by simp [hL, hL']; omega)
  intro i h1 h2
  have hi : i < 512 := by simp [hL'] at h1; omega
  let j := i / 16; let k := i % 16
  have hCh := hChunks j (by omega)
  rw [encodeLE_w128_word128OfBytesLE (by omega), show 16 * (src / 16 + j) = src + 16 * j by omega] at hCh
  have hGet := congrArg (fun l => l[k]?) hCh
  have hLhs : ((stack'.drop (dst + 16 * j)).take 16)[k]? = some (stack'[dst + i]'(by omega)) := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; congr 2; omega
  have hRhs : ((stack.drop (src + 16 * j)).take 16)[k]? = some (stack[src + i]'(by omega)) := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; congr 2; omega
  rw [hLhs, hRhs] at hGet
  simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hGet

private theorem kg_promoteOps_empty_eq_map_orig (ops : List Op) (aenv : List AbsPtr) :
    promoteOps [] [] aenv ops = ops.map .orig := by
  induction ops generalizing aenv with
  | nil => rfl
  | cons op rest ih =>
      cases op with
      | load w addr =>
          simp only [promoteOps, List.map_cons, ih]
          cases absEnvGet aenv addr <;> rfl
      | store w addr val =>
          simp only [promoteOps, List.map_cons, ih]
          cases absEnvGet aenv addr <;> rfl
      | call sym cc args =>
          have hGo : ∀ acc l, extractCallOutSlots.go [] aenv acc l = acc := by
            intro acc l; induction l generalizing acc with
            | nil => rfl
            | cons a r ihr =>
                simp only [extractCallOutSlots.go]
                cases absEnvGet aenv a <;> simp [findPromotedFieldAt, findPromotedFieldAt.go, ihr]
          have hE : extractCallOutSlots [] aenv args = [] := hGo [] args
          simp [promoteOps, hE, lookupRetArity, ih]
      | callInd target cc args =>
          simp [promoteOps, lookupRetArity, ih]
      | _ => simp [promoteOps, ih]

private theorem kg_stepExtBr_preserves_bases {ecfg : ExtCfg}
    {symMap : SymId → Int → Option ExtVal} {allocaMap : AllocaId → Int → Option ExtVal}
    {blk : V4Block} {sargs ns : List ExtVal} {nb : BlockId} {ebufs ebufs' : List ExtBuf}
    {bases : Nat → BitVec 64}
    (hBr : stepExtBr ecfg symMap allocaMap blk sargs ebufs = some (nb, ns, ebufs'))
    (hB : ∀ i eb, ebufs[i]? = some eb → eb.base = bases i) :
    ∀ i eb, ebufs'[i]? = some eb → eb.base = bases i := by
  simp only [stepExtBr] at hBr
  cases hT : blk.term <;> rw [hT] at hBr <;> try cases hBr
  cases hOps : stepExtOpsFast ecfg symMap allocaMap blk.ops sargs.reverse ebufs with
  | none => rw [hOps] at hBr; cases hBr
  | some p =>
      rcases p with ⟨_, _⟩
      simp only [hOps, strictExtValList_id, strictExtBufs_id, Option.some.injEq, Prod.mk.injEq] at hBr
      rcases hBr with ⟨_, _, rfl⟩
      exact MlKemV5SymEngine.stepExtOpsFast_preserves_bases hOps hB

private theorem addCst7HalvesFast_equiv {fb : KgFastBuf} {eb : ExtBuf} (hEq : fb.Equiv eb) :
    (addCst7HalvesFast fb).Equiv (addCst7HalvesClean eb) := by
  rcases hEq with ⟨h1, h2, h3, h4, h5, h6, h7, hTr⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  have hS1 := kgTrieStore_equiv hTr (by omega : 2384 % 8 = 0) (Or.inl rfl) (.val (.int .w64 0#64))
  exact kgTrieStore_equiv hS1 (by omega : 2392 % 8 = 0) (Or.inl rfl) (.val (.int .w64 4#64))

private theorem compact_b144_b148_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    (c : BitVec 64) (hAlign : (ab 0).toNat % 16 = 0)
    {stack : List (BitVec 8)} (hLen : stack.length = 25440)
    (hCst64 : (stack.drop 64).take 16 = Val.encodeLE .w128 (.v128 kgCst7Vec))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ lo n, kgDisjointRange lo n 2384 2072 = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      (stack'.drop 2400).take 512 = (stack.drop 2384).take 512 →
      (stack'.drop 2912).take 512 = (stack.drop 2928).take 512 →
      (stack'.drop 3424).take 512 = (stack.drop 3472).take 512 →
      (stack'.drop 3936).take 512 = (stack.drop 4016).take 512 →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 149
        ((b149EntrySArgsRaw c 0#64 4#64).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 144
      ((b144EntrySArgs c).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  let f : Nat → BitVec 128 := fun k => word128OfBytesLE stack (16 * k)
  let bases := kgBasesFn (ab 0) envCtx
  have hSp64 : SpillsMatch stack [(64, kgCst7Vec)] := fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; exact ⟨by decide, hCst64⟩
  have hEval := compact_path_ok (ab 0) envCtx c f stack
  unfold compactEval at hEval
  cases hMk : mkKgFastBuf (ab 0) (some f) [(64, kgCst7Vec)] [] stack with
  | none => rw [hMk] at hEval; cases hEval
  | some fb0 =>
    rw [hMk] at hEval; dsimp only at hEval
    cases hBlk144 : mlkemV5KyberKg_l1.blocks[144]? with
    | none => rw [hBlk144] at hEval; cases hEval
    | some blk144 =>
      cases hBlk145 : mlkemV5KyberKg_l1.blocks[145]? with
      | none => rw [hBlk144, hBlk145] at hEval; cases hEval
      | some blk145 =>
        rw [hBlk144, hBlk145] at hEval; dsimp only at hEval
        cases h144F : stepKgFastBr kgExtCfg kgSymMap kgAllocaMap blk144 (b144EntrySArgs c) fb0 (kgRoExtBufs envCtx) with
        | none => rw [h144F] at hEval; cases hEval
        | some p144 =>
          rcases p144 with ⟨b145, s145, fb145⟩
          by_cases hB145 : b145 = 145
          · subst hB145
            simp only [h144F, beq_self_eq_true, ↓reduceIte] at hEval
            cases h145aF : stepKgFastOps kgExtCfg kgSymMap kgAllocaMap (blk145.ops.take 118) (KGChunkEnv.ofArgs s145) fb145 (kgRoExtBufs envCtx) with
            | none => rw [h145aF] at hEval; cases hEval
            | some p145a =>
              rcases p145a with ⟨fe145a, fb145a⟩
              rw [h145aF] at hEval; dsimp only at hEval
              cases h145bF : stepKgFastOps kgExtCfg kgSymMap kgAllocaMap (blk145.ops.drop 118) fe145a (addCst7HalvesFast fb145a) (kgRoExtBufs envCtx) with
              | none => rw [h145bF] at hEval; cases hEval
              | some p145b =>
                rcases p145b with ⟨fe145b, fb145b⟩
                rw [h145bF] at hEval; dsimp only at hEval
                cases hT145 : blk145.term with
                | br nb146 argVs =>
                  by_cases hNb146 : nb146 = 146
                  · subst hNb146
                    simp only [hT145, beq_self_eq_true, ↓reduceIte] at hEval
                    cases hRestF : runKgFastPath [none, none, some false] 146
                        (forceExtValList (argVs.map (kgEnvGetFE fe145b))) fb145b (kgRoExtBufs envCtx) with
                    | none => rw [hRestF] at hEval; cases hEval
                    | some pRest =>
                      rcases pRest with ⟨bEnd, sEnd, fbEnd, conds⟩
                      rw [hRestF] at hEval
                      simp only [Option.some.injEq, Prod.mk.injEq] at hEval
                      rcases hEval with ⟨hSlot2384F, rfl, rfl, _, hBaseEnd, hLenEnd, hDqEnd, hCbEnd, hClobEnd, hOut16EqF, rfl⟩
                      unfold mkKgFastBuf at hMk
                      simp only [Option.map_eq_some_iff] at hMk
                      rcases hMk with ⟨tr0, hInitTr, rfl⟩
                      let raw := [(64, kgCst7Vec)].map (fun p => (p.1, MemW.w128, ExtVal.val (.v128 p.2))) ++ ([] : List (Nat × ExtVal)).map (fun p => (p.1, MemW.w64, p.2))
                      let eb0Init : ExtBuf :=
                        { base := ab 0, len := 25440, dq := .full, constBytes := some stack, readConst := false,
                          chunk16 := some f, slots := kgInitListAux raw.reverse [], clobbered := [] }
                      have hTr0Eq : kgTrieEquiv tr0 (kgInitListAux raw.reverse []) :=
                        kgInitSlotsAux_equiv raw.reverse
                          (And.intro (And.intro (fun _ h => (nomatch h)) (fun _ h => (nomatch h)))
                            (fun _ _ => by simp [MlKemV5SymEngine.NatTrie.get?])) hInitTr
                      let fb0Init : KgFastBuf :=
                        { base := ab 0, len := 25440, dq := .full, constBytes := some stack,
                          readConst := false, chunk16 := some f, slots := tr0, clobbered := [] }
                      have hFb0Eq : KgFastBuf.Equiv fb0Init eb0Init :=
                        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hTr0Eq⟩
                      have hM0 : ExtBufsMatch bases (eb0Init :: kgRoExtBufs envCtx)
                          (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) := by
                        have hOrig := mkKgExtBufs_matches (ab 0) envCtx (some f) [(64, kgCst7Vec)] [] hLen
                          (fun g k hEq hFit => by cases hEq; exact (encodeLE_w128_word128OfBytesLE (by omega)).symm)
                          hSp64 (cache8Match_nil _ _)
                        rcases MlKemV5SymEngine.extBufsMatch_cons_elim hOrig with ⟨c0, roM, hEqM, hM0', hMRo⟩
                        cases hEqM
                        refine MlKemV5SymEngine.extBufsMatch_cons ?_ hMRo
                        rcases hM0' with ⟨bs, hC0, hL0, hB0', hCb0, hCh0, hSl0⟩
                        refine ⟨bs, hC0, hL0, hB0', hCb0, hCh0, fun off w ev hMem => ?_⟩
                        rcases kgInitListAux_subset raw.reverse [] (off, w, ev) hMem with hInRev | hNil
                        · exact hSl0 off w ev (List.mem_reverse.mp hInRev)
                        · cases hNil
                      have hB0 : ∀ i eb, (eb0Init :: kgRoExtBufs envCtx)[i]? = some eb → eb.base = bases i :=
                        kgBasesFn_agree_with_ro (ab 0) envCtx _ rfl
                      obtain ⟨eb145, h144, hEq145⟩ := stepKgFastBr_sound hFb0Eq h144F
                      obtain ⟨eb145a, h145a, hEq145a⟩ := stepKgFastOps_sound _ (KGChunkEnv.toList_ofArgs s145) hEq145 h145aF
                      have hEq145a' := addCst7HalvesFast_equiv hEq145a
                      obtain ⟨eb145b, h145b, hEq145b⟩ := stepKgFastOps_sound _ rfl hEq145a' h145bF
                      rw [← MlKemV5SymEngine.stepExtOpsFast_eq] at h145a h145b
                      have hArgsMap : argVs.map (kgEnvGetFE fe145b) = argVs.map (extEnvGet fe145b.toList) :=
                        List.map_congr_left fun v _ => kgEnvGetFE_eq rfl v
                      rw [hArgsMap] at hRestF
                      obtain ⟨ebEnd, hRest, hEqEnd⟩ := runKgFastPath_sound [none, none, some false] hEq145b hRestF
                      have hSlot2384 : lookupSlot 2384 .w128 eb145a.slots = some (.val (.v128 kgCst7Vec)) := by
                        rw [← kgTrieLookup_eq hEq145a.2.2.2.2.2.2.2 2384 .w128]; exact hSlot2384F
                      rcases hEqEnd with ⟨hEB, hEL, hEDq, hECb, _, _, hECl, hETr⟩
                      rw [hEB] at hBaseEnd; rw [hEL] at hLenEnd; rw [hEDq] at hDqEnd; rw [hECb] at hCbEnd; rw [hECl] at hClobEnd
                      have hOut16Eq : (compactOutC16 f).map (fun (p : Nat × BitVec 128) => lookupSlot p.1 .w128 ebEnd.slots) =
                          (compactOutC16 f).map (fun p => some (.val (.v128 p.2))) := by
                        rw [← hOut16EqF]; exact List.map_congr_left fun p _ => (kgTrieLookup_eq hETr p.1 .w128).symm
                      have hB145s := kg_stepExtBr_preserves_bases h144 hB0
                      have hB145a := MlKemV5SymEngine.stepExtOpsFast_preserves_bases h145a hB145s
                      have hB145a' : ∀ i eb, (addCst7HalvesClean eb145a :: kgRoExtBufs envCtx)[i]? = some eb → eb.base = bases i := by
                        intro i eb hi; cases i with
                        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact hB145a 0 eb145a rfl
                        | succ j => exact hB145a (j + 1) eb hi
                      have hB145b := MlKemV5SymEngine.stepExtOpsFast_preserves_bases h145b hB145a'
                      refine MlKemV5SymEngine.bufReaches_br_of_stepExtOpsFast_rel (bases := bases)
                        (hBlk := hBlk144)
                        (fun _ => hAlign) hB0 (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx)
                        h144 (MlKemV5SymEngine.extEnvMatches_map_eval (by rfl)) hM0 fun args145 m145 hArgs145 hM145 => ?_
                      have hOps145 : (promoteBlock Mem2RegPlan.empty 145 blk145).ops =
                          (blk145.ops.take 118).map .orig ++ ((blk145.ops.drop 118).map .orig ++ []) := by
                        simp only [promoteBlock, Mem2RegPlan.empty, List.append_nil, ← List.map_append,
                          List.take_append_drop, kg_promoteOps_empty_eq_map_orig]
                      refine BufReaches.step_blk_eq (b := 145) (blk := blk145) hBlk145 hOps145 ?_
                      refine MlKemV5SymEngine.bufFuncMReaches_of_stepExtOpsFast_rel (bases := bases)
                        (fun _ => hAlign) hB145s (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx)
                        h145a (List.forall₂_reverse_iff.mpr hArgs145) hM145 fun env145a m145a hEnv145a hM145a => ?_
                      rcases MlKemV5SymEngine.extBufsMatch_cons_elim hM145a with ⟨c0a, mRestA, rfl, hMc0a, hMrestA⟩
                      have hM145a' : ExtBufsMatch bases (addCst7HalvesClean eb145a :: kgRoExtBufs envCtx) (c0a :: mRestA) :=
                        MlKemV5SymEngine.extBufsMatch_cons (extBuf_addCst7HalvesClean_matches hMc0a hSlot2384) hMrestA
                      refine MlKemV5SymEngine.bufFuncMReaches_of_stepExtOpsFast_rel (bases := bases)
                        (fun _ => hAlign) hB145a' (kgSymMap_ok (ab 0) envCtx) (kgAllocaMap_ok ab envCtx)
                        h145b hEnv145a hM145a' fun env145b m145b hEnv145b hM145b => ?_
                      simp only [evalPromotedOps, hT145, evalPromotedTerm]
                      refine BufFuncMReaches.ret ?_
                      have hArgs146 : ExtEnvMatches bases (forceExtValList (argVs.map (extEnvGet fe145b.toList))) (envGetList env145b argVs) := by
                        rw [forceExtValList_eq]; exact MlKemV5SymEngine.extEnvGetList_matches hEnv145b argVs
                      refine bufReaches_of_runKgExtPath hAlign [none, none, some false] 146 149 _ _ _ _ _ _ _
                        hB145b hRest (fun p hp v hv => by simp only [List.mem_singleton] at hp; subst hp; simpa [ExtVal.Matches] using hv)
                        hArgs146 hM145b fun args149 m149 hArgs149 hM149 => ?_
                      rcases kgExtBufsMatch_ro_tail hBaseEnd hDqEnd hM149 with ⟨stack', rfl, hM0'⟩
                      have hArgs149Eq := MlKemV5SymEngine.extEnvMatches_eq_map_eval (by rfl) hArgs149
                      rw [hArgs149Eq]
                      have ⟨hLen', hPres⟩ : stack'.length = 25440 ∧
                          ∀ lo n, kgDisjointRange lo n 2384 2072 = true → (stack'.drop lo).take n = (stack.drop lo).take n := by
                        rcases hM0' with ⟨bs', hEq, hL', _, hCb, _⟩
                        have hBsEq : bs' = stack' := (BufCell.init.inj hEq).2.2.symm
                        subst hBsEq
                        exact ⟨hL'.trans hLenEnd, fun lo n hD =>
                          hCb stack lo n hCbEnd (allDisjoint_of_clobInBoxes hClobEnd (by simpa [allDisjoint] using hD))⟩
                      have hOut16 := spillsMatch_of_lookupSlot_eq hM0' hLen' hOut16Eq
                      have hRow : ∀ r < 4, (stack'.drop (2400 + 512 * r)).take 512 = (stack.drop (2384 + 544 * r)).take 512 := fun r hr =>
                        slice512_eq_of_chunks16 hLen hLen' (by omega) (by omega) (by omega) fun j hj =>
                          (hOut16 _ (by simp only [compactOutC16, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨r, hr, j, hj, rfl⟩)).2
                      exact hCont stack' hLen' hPres (hRow 0 (by omega)) (hRow 1 (by omega)) (hRow 2 (by omega)) (hRow 3 (by omega))
                  · simp only [hT145, beq_iff_eq, hNb146, ↓reduceIte] at hEval; cases hEval
                | condBr _ _ _ _ _ | switch _ _ _ | ret _ | tailCall _ _ | tailCallInd _ _ | unreachable =>
                    rw [hT145] at hEval; cases hEval
          · simp only [h144F, beq_iff_eq, hB145, ↓reduceIte] at hEval; cases hEval

/-! ### 7B. Writeback (`b149..b152 → b3`) via `wpOps_kgExt_seg` & `wpOps_call_memcpy_full` -/

private def b150EntrySArgs (c : Nat) : List ExtVal :=
  [ .ptr 0 2384, .ptr 2 0, .val (.int .w64 4#64), .ptr 0 25040,
    .val (.int .w64 (BitVec.ofNat 64 (c + 1))), .ptr 0 23768, .ptr 0 25504,
    .val (.int .w64 544#64), .val (.int .w64 1#64), .val (.int .w64 0#64),
    .ptr 0 (10704 + 512 * c) ]

private def b151EntrySArgs (c : Nat) : List ExtVal :=
  [ .ptr 0 2384, .ptr 2 0, .val (.int .w64 4#64), .ptr 0 25040,
    .val (.int .w64 (BitVec.ofNat 64 (c + 1))), .ptr 0 23768, .ptr 0 25504,
    .val (.int .w64 544#64), .val (.int .w64 2#64), .val (.int .w64 0#64),
    .ptr 0 (10704 + 512 * c) ]

private def b152EntrySArgs (c : Nat) : List ExtVal :=
  [ .ptr 0 2384, .ptr 2 0, .ptr 0 25040,
    .val (.int .w64 (BitVec.ofNat 64 (c + 1))), .ptr 0 23768, .ptr 0 25504,
    .val (.int .w64 544#64), .ptr 0 (10704 + 512 * c) ]

private def b3EntrySArgs (c : Nat) : List ExtVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (c + 1))), .ptr 0 2384, .ptr 2 0,
    .ptr 0 25040, .ptr 0 23768, .ptr 0 25504, .val (.int .w64 544#64) ]

private def wbBlk3CallsOk (ab0 : BitVec 64) (envCtx : Arm64EnvCtx)
    (blkId : BlockId) (s0 s1 s2 : Nat)
    (inSArgs outSArgs : List ExtVal) (ret0 ret1 ret2 : Val)
    (src1 dst3 : Nat) (wr0 : List (Nat × Nat)) (nextB : BlockId) (isCondFalse : Bool)
    (stack0 stack1 stack2 stack3 : List (BitVec 8)) : Prop :=
  let blk := kgBlk blkId
  let mkB := fun st => mkKgExtBuf ab0 none [] [] st :: kgRoExtBufs envCtx
  match blk.ops[s0]?, blk.ops[s1]?, blk.ops[s2]? with
  | some (.call 1 1 av0), some (.call 1 1 av1), some (.call 1 1 av2) =>
      match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap (blk.ops.take s0) inSArgs.reverse (mkB stack0) with
      | some (e0, sb0 :: ro0) =>
          match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((blk.ops.drop (s0 + 1)).take (s1 - s0 - 1)) (.val ret0 :: e0) (mkB stack1) with
          | some (e1, sb1 :: ro1) =>
              match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((blk.ops.drop (s1 + 1)).take (s2 - s1 - 1)) (.val ret1 :: e1) (mkB stack2) with
              | some (e2, sb2 :: ro2) =>
                  match stepKgExtOps kgExtCfg kgSymMap kgAllocaMap (blk.ops.drop (s2 + 1)) (.val ret2 :: e2) (mkB stack3) with
                  | some (e3, sb3 :: ro3) =>
                      let termOk :=
                        if isCondFalse then
                          match blk.term with
                          | .condBr cv _ _ fb fvs =>
                              extEnvGet e3 cv = .val (.bool false) ∧ fb = nextB ∧ fvs.map (extEnvGet e3) = outSArgs
                          | _ => False
                        else
                          match blk.term with
                          | .br nb vs => nb = nextB ∧ vs.map (extEnvGet e3) = outSArgs
                          | _ => False
                      termOk ∧
                      (extEnvAllExact inSArgs, extEnvAllExact outSArgs,
                       av0.map (extEnvGet e0), av1.map (extEnvGet e1), av2.map (extEnvGet e2),
                       ro0, ro1, ro2, ro3,
                       sb0.base, sb0.len, sb0.dq, sb0.constBytes, sb0.clobbered,
                       sb1.base, sb1.len, sb1.dq, sb1.constBytes, sb1.clobbered,
                       sb2.base, sb2.len, sb2.dq, sb2.constBytes, sb2.clobbered,
                       sb3.base, sb3.len, sb3.dq, sb3.constBytes, sb3.clobbered) =
                      (true, true,
                       [.ptr 0 21080, .ptr 0 src1, .val (.int .w64 512#64)],
                       [.ptr 0 23504, .ptr 0 21072, .val (.int .w64 520#64)],
                       [.ptr 0 dst3, .ptr 0 23512, .val (.int .w64 512#64)],
                       kgRoExtBufs envCtx, kgRoExtBufs envCtx, kgRoExtBufs envCtx, kgRoExtBufs envCtx,
                       ab0, 25440, .full, some stack0, wr0,
                       ab0, 25440, .full, some stack1, [],
                       ab0, 25440, .full, some stack2, [],
                       ab0, 25440, .full, some stack3, [])
                  | _ => False
              | _ => False
          | _ => False
      | _ => False
  | _, _, _ => False

private theorem list_split_3calls {α : Type} (l : List α) {s0 s1 s2 : Nat} {a0 a1 a2 : α}
    (h01 : s0 < s1) (h12 : s1 < s2)
    (ha0 : l[s0]? = some a0) (ha1 : l[s1]? = some a1) (ha2 : l[s2]? = some a2) :
    l = l.take s0 ++ (a0 :: ((l.drop (s0 + 1)).take (s1 - s0 - 1) ++
      (a1 :: ((l.drop (s1 + 1)).take (s2 - s1 - 1) ++ (a2 :: l.drop (s2 + 1)))))) := by
  have hLen2 : s2 < l.length := (List.getElem?_eq_some_iff.mp ha2).1
  have hDrop2 : l.drop s2 = a2 :: l.drop (s2 + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), (List.getElem?_eq_some_iff.mp ha2).2]
  have hDrop1 : l.drop s1 = a1 :: ((l.drop (s1 + 1)).take (s2 - s1 - 1) ++ (a2 :: l.drop (s2 + 1))) := by
    rw [List.drop_eq_getElem_cons (by omega), (List.getElem?_eq_some_iff.mp ha1).2]
    congr 1; conv_lhs => rw [← List.take_append_drop (s2 - s1 - 1) (l.drop (s1 + 1))]
    rw [List.drop_drop, show s1 + 1 + (s2 - s1 - 1) = s2 by omega, hDrop2]
  have hDrop0 : l.drop s0 = a0 :: ((l.drop (s0 + 1)).take (s1 - s0 - 1) ++
      (a1 :: ((l.drop (s1 + 1)).take (s2 - s1 - 1) ++ (a2 :: l.drop (s2 + 1))))) := by
    rw [List.drop_eq_getElem_cons (by omega), (List.getElem?_eq_some_iff.mp ha0).2]
    congr 1; conv_lhs => rw [← List.take_append_drop (s1 - s0 - 1) (l.drop (s0 + 1))]
    rw [List.drop_drop, show s0 + 1 + (s1 - s0 - 1) = s1 by omega, hDrop1]
  conv_lhs => rw [← List.take_append_drop s0 l]; rw [hDrop0]

private theorem updateBytes_memcpy_props {st : List (BitVec 8)} {dst src n : Nat}
    (hLen : st.length = 25440) (hDst : dst + n ≤ 25440) (hSrc : src + n ≤ 25440) :
    let st' := updateBytes st dst ((st.drop src).take n)
    st'.length = 25440 ∧
    (st'.drop dst).take n = (st.drop src).take n ∧
    (∀ lo m, kgDisjointRange lo m dst n = true → (st'.drop lo).take m = (st.drop lo).take m) := by
  have hSlLen : ((st.drop src).take n).length = n := by simp [hLen]; omega
  have hEnd : dst + ((st.drop src).take n).length ≤ st.length := by omega
  refine ⟨by rw [MlKemV5SymEngine.updateBytes_length hEnd, hLen],
    by simpa [hSlLen] using MlKemV5SymEngine.updateBytes_slice_eq hEnd,
    fun lo m hD => by
      rw [kgDisjointRange, MlKemV5SymEngine.disjointRange_iff] at hD
      exact MlKemV5SymEngine.updateBytes_slice_disjoint hEnd (by omega)⟩

private theorem wp_writeback_3calls
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {blkId nextB : BlockId} {s0 s1 s2 src1 dst3 : Nat}
    {inSArgs outSArgs : List ExtVal} {wr0 : List (Nat × Nat)} {isCondFalse : Bool}
    {stack : List (BitVec 8)}
    (hAlign : (ab 0).toNat % 16 = 0) (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hMemcpy : KyberKgSampleMemcpyOk envCtx)
    (hBlkSome : (mlkemV5KyberKg_l1.blocks[blkId]?).isSome = true)
    (hLen : stack.length = 25440) (h01 : s0 < s1) (h12 : s1 < s2)
    (hSrc1 : src1 + 512 ≤ 4448) (hDst3Lo : 10704 ≤ dst3) (hDst3Hi : dst3 + 512 ≤ 18896)
    (hWr0DisjSrc1 : allDisjoint wr0 src1 512 = true)
    (hOk : ∀ ret0 ret1 ret2 st1 st2 st3,
      wbBlk3CallsOk (ab 0) envCtx blkId s0 s1 s2 inSArgs outSArgs ret0 ret1 ret2
        src1 dst3 wr0 nextB isCondFalse stack st1 st2 st3)
    (hCont : ∀ stack', stack'.length = 25440 →
      (stack'.drop dst3).take 512 = (stack.drop src1).take 512 →
      (∀ lo n, allDisjoint wr0 lo n = true →
        kgDisjointRange lo n 21080 512 = true →
        kgDisjointRange lo n 23504 520 = true →
        kgDisjointRange lo n dst3 512 = true →
        (stack'.drop lo).take n = (stack.drop lo).take n) →
      (ptsTo (ab 0) .full stack' ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost nextB (outSArgs.map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) []) :
    (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost blkId (inSArgs.map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) [] := by
  let bases := kgBasesFn (ab 0) envCtx
  refine arm64WpPromotedBlock_of_wpBlockTerm_kept25440 ?_
  refine wpBlockTerm_enter_arm64 (kgBlk_getElem? blkId hBlkSome) ?_
  rw [← List.map_reverse]
  have hOk0 := hOk (.int .w64 0#64) (.int .w64 0#64) (.int .w64 0#64) stack stack stack
  dsimp only [wbBlk3CallsOk] at hOk0
  split at hOk0; swap; · exact hOk0.elim
  rename_i av0 av1 av2 hC0 hC1 hC2
  rw [list_split_3calls (kgBlk blkId).ops h01 h12 hC0 hC1 hC2]
  have hEvalMemcpy : ∀ {senv : List ExtVal} {env : List Val} {av : List VarId} {d s n : Nat},
      ExtEnvMatches bases senv env → av.map (extEnvGet senv) = [.ptr 0 d, .ptr 0 s, .val (.int .w64 (BitVec.ofNat 64 n))] →
      envGetList env av = [.int .w64 (ab 0 + BitVec.ofNat 64 d), .int .w64 (ab 0 + BitVec.ofNat 64 s), .int .w64 (BitVec.ofNat 64 n)] := by
    intro senv env av d s n hE hA
    have hM := MlKemV5SymEngine.extEnvGetList_matches hE av
    rw [hA] at hM; rw [MlKemV5SymEngine.extEnvMatches_eq_map_eval rfl hM]
    cases d <;> cases s <;> simp [ExtVal.eval, bases, kgBasesFn]
  -- Segment 0
  cases hSt0 : stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk blkId).ops.take s0) inSArgs.reverse
      (mkKgExtBuf (ab 0) none [] [] stack :: kgRoExtBufs envCtx) with
  | none => simp [hSt0] at hOk0
  | some p0 =>
    rcases p0 with ⟨e0, b0s⟩; cases b0s with
    | nil => simp [hSt0] at hOk0
    | cons sb0 ro0 =>
      have ⟨hExIn, hAv0, hRo0, hB0, hL0, hD0, hCb0, hWr0⟩ :
          extEnvAllExact inSArgs = true ∧
          av0.map (extEnvGet e0) = [.ptr 0 21080, .ptr 0 src1, .val (.int .w64 512#64)] ∧
          ro0 = kgRoExtBufs envCtx ∧ sb0.base = ab 0 ∧ sb0.len = 25440 ∧
          sb0.dq = .full ∧ sb0.constBytes = some stack ∧ sb0.clobbered = wr0 := by
        simp only [hSt0] at hOk0
        split at hOk0; swap; · exact hOk0.elim
        split at hOk0; swap; · exact hOk0.elim
        split at hOk0; swap; · exact hOk0.elim
        simp only [Prod.mk.injEq] at hOk0
        rcases hOk0.2 with ⟨hei, _, ha0, _, _, hr0, _, _, _, hb0, hl0, hd0, hcb0, hw0, _⟩
        exact ⟨hei, ha0, hr0, hb0, hl0, hd0, hcb0, hw0⟩
      rw [hRo0] at hSt0
      have hExInRev : extEnvAllExact inSArgs.reverse = true := by
        have hEqAll : ∀ l, extEnvAllExact l = l.all MlKemV5SymEngine.extValIsExact := fun l => by
          induction l with | nil => rfl | cons a t ih => simp [extEnvAllExact, ih]
        rw [hEqAll, List.all_reverse, ← hEqAll]; exact hExIn
      refine wpOps_kgExt_seg hAlign hLen (spillsMatch_nil _) (cache8Match_nil _ _)
        (MlKemV5SymEngine.extEnvMatches_map_eval hExInRev) hSt0 hB0 hL0 hD0 hCb0 fun env0 st0 hEnv0 hLen0 hPres0 _ => ?_
      rw [hWr0] at hPres0
      refine wpOps_call_memcpy_full hBase hMemcpy hLen0 (by omega) (by omega) (by omega) (Or.inr (by omega))
        (hEvalMemcpy hEnv0 hAv0) fun ret0 => ?_
      set st1 := updateBytes st0 21080 ((st0.drop src1).take 512)
      have ⟨hLen1, hSl1, hPres1⟩ := updateBytes_memcpy_props hLen0 (dst := 21080) (src := src1) (n := 512) (by omega) (by omega)
      -- Segment 1
      have hOk1 := hOk ret0 (.int .w64 0#64) (.int .w64 0#64) st1 st1 st1
      simp only [wbBlk3CallsOk, hC0, hC1, hC2, hSt0] at hOk1
      cases hSt1 : stepKgExtOps kgExtCfg kgSymMap kgAllocaMap (((kgBlk blkId).ops.drop (s0 + 1)).take (s1 - s0 - 1))
          (.val ret0 :: e0) (mkKgExtBuf (ab 0) none [] [] st1 :: kgRoExtBufs envCtx) with
      | none => simp [hSt1] at hOk1
      | some p1 =>
        rcases p1 with ⟨e1, b1s⟩; cases b1s with
        | nil => simp [hSt1] at hOk1
        | cons sb1 ro1 =>
          have ⟨hAv1, hRo1, hB1, hL1, hD1, hCb1, hWr1⟩ :
              av1.map (extEnvGet e1) = [.ptr 0 23504, .ptr 0 21072, .val (.int .w64 520#64)] ∧
              ro1 = kgRoExtBufs envCtx ∧ sb1.base = ab 0 ∧ sb1.len = 25440 ∧
              sb1.dq = .full ∧ sb1.constBytes = some st1 ∧ sb1.clobbered = [] := by
            simp only [hSt1] at hOk1
            split at hOk1; swap; · exact hOk1.elim
            split at hOk1; swap; · exact hOk1.elim
            simp only [Prod.mk.injEq] at hOk1
            rcases hOk1.2 with ⟨_, _, _, ha1, _, _, hr1, _, _, _, _, _, _, _, hb1, hl1, hd1, hcb1, hw1, _⟩
            exact ⟨ha1, hr1, hb1, hl1, hd1, hcb1, hw1⟩
          rw [hRo1] at hSt1
          refine wpOps_kgExt_seg hAlign hLen1 (spillsMatch_nil _) (cache8Match_nil _ _)
            (List.Forall₂.cons (a := .val ret0) (b := ret0) (by rfl : ExtVal.Matches bases (.val ret0) ret0) hEnv0)
            hSt1 hB1 hL1 hD1 hCb1 fun env1 st1' hEnv1 hLen1' hPres1' _ => ?_
          rw [hWr1] at hPres1'; have hEq1 := stack_eq_of_wr_nil hLen1 hLen1' hPres1'; subst hEq1
          refine wpOps_call_memcpy_full hBase hMemcpy hLen1 (by omega) (by omega) (by omega) (Or.inr (by omega))
            (hEvalMemcpy hEnv1 hAv1) fun ret1 => ?_
          set st2 := updateBytes st1 23504 ((st1.drop 21072).take 520)
          have ⟨hLen2, hSl2, hPres2⟩ := updateBytes_memcpy_props hLen1 (dst := 23504) (src := 21072) (n := 520) (by omega) (by omega)
          -- Segment 2
          have hOk2 := hOk ret0 ret1 (.int .w64 0#64) st1 st2 st2
          simp only [wbBlk3CallsOk, hC0, hC1, hC2, hSt0, hSt1] at hOk2
          cases hSt2 : stepKgExtOps kgExtCfg kgSymMap kgAllocaMap (((kgBlk blkId).ops.drop (s1 + 1)).take (s2 - s1 - 1))
              (.val ret1 :: e1) (mkKgExtBuf (ab 0) none [] [] st2 :: kgRoExtBufs envCtx) with
          | none => simp [hSt2] at hOk2
          | some p2 =>
            rcases p2 with ⟨e2, b2s⟩; cases b2s with
            | nil => simp [hSt2] at hOk2
            | cons sb2 ro2 =>
              have ⟨hAv2, hRo2, hB2, hL2, hD2, hCb2, hWr2⟩ :
                  av2.map (extEnvGet e2) = [.ptr 0 dst3, .ptr 0 23512, .val (.int .w64 512#64)] ∧
                  ro2 = kgRoExtBufs envCtx ∧ sb2.base = ab 0 ∧ sb2.len = 25440 ∧
                  sb2.dq = .full ∧ sb2.constBytes = some st2 ∧ sb2.clobbered = [] := by
                simp only [hSt2] at hOk2
                split at hOk2; swap; · exact hOk2.elim
                simp only [Prod.mk.injEq] at hOk2
                rcases hOk2.2 with ⟨_, _, _, _, ha2, _, _, hr2, _, _, _, _, _, _, _, _, _, _, _, hb2, hl2, hd2, hcb2, hw2, _⟩
                exact ⟨ha2, hr2, hb2, hl2, hd2, hcb2, hw2⟩
              rw [hRo2] at hSt2
              refine wpOps_kgExt_seg hAlign hLen2 (spillsMatch_nil _) (cache8Match_nil _ _)
                (List.Forall₂.cons (a := .val ret1) (b := ret1) (by rfl : ExtVal.Matches bases (.val ret1) ret1) hEnv1)
                hSt2 hB2 hL2 hD2 hCb2 fun env2 st2' hEnv2 hLen2' hPres2' _ => ?_
              rw [hWr2] at hPres2'; have hEq2 := stack_eq_of_wr_nil hLen2 hLen2' hPres2'; subst hEq2
              refine wpOps_call_memcpy_full hBase hMemcpy hLen2 (by omega) (by omega) (by omega) (Or.inl (by omega))
                (hEvalMemcpy hEnv2 hAv2) fun ret2 => ?_
              set st3 := updateBytes st2 dst3 ((st2.drop 23512).take 512)
              have ⟨hLen3, hSl3, hPres3⟩ := updateBytes_memcpy_props hLen2 (dst := dst3) (src := 23512) (n := 512) (by omega) (by omega)
              -- Segment 3 + terminator
              have hOk3 := hOk ret0 ret1 ret2 st1 st2 st3
              simp only [wbBlk3CallsOk, hC0, hC1, hC2, hSt0, hSt1, hSt2] at hOk3
              cases hSt3 : stepKgExtOps kgExtCfg kgSymMap kgAllocaMap ((kgBlk blkId).ops.drop (s2 + 1))
                  (.val ret2 :: e2) (mkKgExtBuf (ab 0) none [] [] st3 :: kgRoExtBufs envCtx) with
              | none => simp [hSt3] at hOk3
              | some p3 =>
                rcases p3 with ⟨e3, b3s⟩; cases b3s with
                | nil => simp [hSt3] at hOk3
                | cons sb3 ro3 =>
                  simp only [hSt3, Prod.mk.injEq] at hOk3
                  rcases hOk3 with ⟨hTermOk, _, hExOut, _, _, _, _, _, _, hRo3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB3, hL3, hD3, hCb3, hWr3⟩
                  rw [hRo3] at hSt3
                  rw [show (kgBlk blkId).ops.drop (s2 + 1) = (kgBlk blkId).ops.drop (s2 + 1) ++ [] from (List.append_nil _).symm]
                  refine wpOps_kgExt_seg hAlign hLen3 (spillsMatch_nil _) (cache8Match_nil _ _)
                    (List.Forall₂.cons (a := .val ret2) (b := ret2) (by rfl : ExtVal.Matches bases (.val ret2) ret2) hEnv2)
                    hSt3 hB3 hL3 hD3 hCb3 fun env3 st3' hEnv3 hLen3' hPres3' _ => ?_
                  rw [hWr3] at hPres3'; have hEq3 := stack_eq_of_wr_nil hLen3 hLen3' hPres3'; subst hEq3
                  have hCopyEq : (st3.drop dst3).take 512 = (stack.drop src1).take 512 := by
                    rw [hSl3, show (st2.drop 23512).take 512 = ((st2.drop 23504).take 520).drop 8 by rw [List.drop_take, List.drop_drop],
                        hSl2, List.drop_take, List.drop_drop, show 21072 + 8 = 21080 by rfl, show 520 - 8 = 512 by rfl, hSl1]
                    exact hPres0 src1 512 hWr0DisjSrc1
                  have hAllPres : ∀ lo n, allDisjoint wr0 lo n = true → kgDisjointRange lo n 21080 512 = true →
                      kgDisjointRange lo n 23504 520 = true → kgDisjointRange lo n dst3 512 = true →
                      (st3.drop lo).take n = (stack.drop lo).take n :=
                    fun lo n d0 d1 d2 d3 => (hPres3 lo n d3).trans ((hPres2 lo n d2).trans ((hPres1 lo n d1).trans (hPres0 lo n d0)))
                  have hNext := wpBlockTerm_of_arm64WpPromotedBlock_kept25440 hBase (hCont st3 hLen3 hCopyEq hAllPres)
                  simp only [wpOps]
                  cases isCondFalse with
                  | true =>
                      simp only [ite_true] at hTermOk
                      cases hTerm : (kgBlk blkId).term with
                      | condBr cv tb tvs fb fvs =>
                          rw [hTerm] at hTermOk
                          rcases hTermOk with ⟨hCv, rfl, hOut⟩
                          have hCvM := MlKemV5SymEngine.extEnvGet_matches hEnv3 cv
                          rw [hCv] at hCvM
                          have hCvEq : envGet env3 cv = .bool false := by simpa [ExtVal.Matches] using hCvM
                          have hOutM := MlKemV5SymEngine.extEnvGetList_matches hEnv3 fvs
                          rw [hOut] at hOutM
                          simp only [wpTerm, hCvEq, Val.asBool, Bool.false_eq_true, ite_false,
                            MlKemV5SymEngine.extEnvMatches_eq_map_eval hExOut hOutM, arm64V4Arch_emitLeak_erased]
                          exact AtomSep.Entails.trans (by sep_perm) (AtomSep.sepConj_mono_right _ hNext)
                      | _ => rw [hTerm] at hTermOk; exact hTermOk.elim
                  | false =>
                      simp only [Bool.false_eq_true, ite_false] at hTermOk
                      cases hTerm : (kgBlk blkId).term with
                      | br nb vs =>
                          rw [hTerm] at hTermOk
                          rcases hTermOk with ⟨rfl, hOut⟩
                          have hOutM := MlKemV5SymEngine.extEnvGetList_matches hEnv3 vs
                          rw [hOut] at hOutM
                          simp only [wpTerm, MlKemV5SymEngine.extEnvMatches_eq_map_eval hExOut hOutM]
                          exact hNext
                      | _ => rw [hTerm] at hTermOk; exact hTermOk.elim

private theorem wb_b149_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : Fin 4)
    (ret0 ret1 ret2 : Val) (st0 st1 st2 st3 : List (BitVec 8)) :
    wbBlk3CallsOk ab0 envCtx 149 22 31 41
      (b149EntrySArgsRaw (BitVec.ofNat 64 c.1) 0#64 4#64) (b150EntrySArgs c.1)
      ret0 ret1 ret2 2400 (10704 + 512 * c.1) [] 150 true st0 st1 st2 st3 := by
  fin_cases c <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

private theorem wb_b150_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : Fin 4)
    (ret0 ret1 ret2 : Val) (st0 st1 st2 st3 : List (BitVec 8)) :
    wbBlk3CallsOk ab0 envCtx 150 14 23 33
      (b150EntrySArgs c.1) (b151EntrySArgs c.1)
      ret0 ret1 ret2 2912 (12752 + 512 * c.1) [] 151 true st0 st1 st2 st3 := by
  fin_cases c <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

private theorem wb_b151_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : Fin 4)
    (ret0 ret1 ret2 : Val) (st0 st1 st2 st3 : List (BitVec 8)) :
    wbBlk3CallsOk ab0 envCtx 151 18 27 37
      (b151EntrySArgs c.1) (b152EntrySArgs c.1)
      ret0 ret1 ret2 3424 (14800 + 512 * c.1) [(4448, 8)] 152 true st0 st1 st2 st3 := by
  fin_cases c <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

private theorem wb_b152_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : Fin 4)
    (ret0 ret1 ret2 : Val) (st0 st1 st2 st3 : List (BitVec 8)) :
    wbBlk3CallsOk ab0 envCtx 152 9 18 29
      (b152EntrySArgs c.1) (b3EntrySArgs c.1)
      ret0 ret1 ret2 3936 (16848 + 512 * c.1) [] 3 false st0 st1 st2 st3 := by
  fin_cases c <;> exact ⟨⟨rfl, rfl⟩, rfl⟩

/-! ### 7C. Latch `b3` (`b3 → b4 (c + 1)` / `b153`) & Full Writeback Composition -/

private theorem b3_path_next_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (c : Fin 3) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some false] 3 4 (b3EntrySArgs c.1) (b4EntrySArgs (BitVec.ofNat 64 (c.1 + 1)))
      none [] [(136, .ptr 0 23515)] [] [] [] [(false, false)] stack := by
  fin_cases c <;> exact ⟨by rfl_kernel⟩

private theorem b3_path_done_ok (ab0 : BitVec 64) (envCtx : Arm64EnvCtx) (stack : List (BitVec 8)) :
    KgPathOk ab0 envCtx [some true] 3 153 (b3EntrySArgs 3) [.ptr 0 25040, .ptr 0 23504, .ptr 0 25504]
      none [] [(136, .ptr 0 23515)] [] [] [] [(true, true)] stack := ⟨by rfl_kernel⟩

private theorem b3_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    (c : Fin 4) (hAlign : (ab 0).toNat % 16 = 0)
    {stack : List (BitVec 8)} (hLen : stack.length = 25440)
    (hPtr136 : (stack.drop 136).take 8 = leBytes64 (ab 0 + 23515#64))
    (hCont :
      (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
        if c.1 < 3 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 4 (b4EntryArgs (ab 0) envCtx (c.1 + 1)) []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 153 (b153Args (ab 0)) []) :
    (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 3 ((b3EntrySArgs c.1).map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) [] := by
  have hIn8 : Cache8Match (kgBasesFn (ab 0) envCtx) stack [(136, .ptr 0 23515)] := fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨by decide, rfl, by simpa [ExtVal.eval, kgBasesFn, encodeLE_w64_eq_leBytes64] using hPtr136⟩
  by_cases hLt : c.1 < 3
  · simp only [hLt, ite_true] at hCont
    have hReach : BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => out = .jump 4 (b4EntryArgs (ab 0) envCtx (c.1 + 1)) [] ∧
          m' = BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx)
        3 ((b3EntrySArgs c.1).map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) []
        (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem :=
      bufReaches_kgPath hAlign hLen (b3_path_next_ok (ab 0) envCtx ⟨c.1, hLt⟩ stack)
        (fun _ _ h => nomatch h) (spillsMatch_nil _) hIn8
        (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl) fun st' hL' hP' _ _ => by
        rw [stack_eq_of_wr_nil hLen hL' hP', show (b4EntrySArgs (BitVec.ofNat 64 (c.1 + 1))).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)) = b4EntryArgs (ab 0) envCtx (c.1 + 1) by simp [b4EntrySArgs, b4EntryArgs, ExtVal.eval, kgBasesFn]]
        exact BufReachesAux.done _ _ _ _ ⟨rfl, rfl⟩
    refine lift_bufReaches_to_kept25440 hReach (fun _ _ _ _ ⟨hJ, hM⟩ => by
      cases hJ; subst hM
      exact AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (interpBufMem_with_ro_inv (ab 0) envCtx stack))
        (AtomSep.Entails.trans (by sep_perm) hCont)) (fun _ _ _ h => nomatch h.1)
  · simp only [hLt, ite_false] at hCont
    have hC3 : c.1 = 3 := by omega
    rw [hC3]
    have hReach : BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
        (fun out m' => out = .jump 153 (b153Args (ab 0)) [] ∧
          m' = BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx)
        3 ((b3EntrySArgs 3).map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) []
        (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem :=
      bufReaches_kgPath hAlign hLen (b3_path_done_ok (ab 0) envCtx stack)
        (fun _ _ h => nomatch h) (spillsMatch_nil _) hIn8
        (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rfl) fun st' hL' hP' _ _ => by
        rw [stack_eq_of_wr_nil hLen hL' hP', show ([.ptr 0 25040, .ptr 0 23504, .ptr 0 25504] : List ExtVal).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)) = b153Args (ab 0) by simp [b153Args, ExtVal.eval, kgBasesFn]]
        exact BufReachesAux.done _ _ _ _ ⟨rfl, rfl⟩
    refine lift_bufReaches_to_kept25440 hReach (fun _ _ _ _ ⟨hJ, hM⟩ => by
      cases hJ; subst hM
      exact AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (interpBufMem_with_ro_inv (ab 0) envCtx stack))
        (AtomSep.Entails.trans (by sep_perm) hCont)) (fun _ _ _ h => nomatch h.1)

private theorem writeback_b149_b152_b3_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    (c : Fin 4) (hAlign : (ab 0).toNat % 16 = 0) (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hMemcpy : KyberKgSampleMemcpyOk envCtx)
    {stack : List (BitVec 8)} (hLen : stack.length = 25440)
    (hPtr136 : (stack.drop 136).take 8 = leBytes64 (ab 0 + 23515#64))
    (hCont : ∀ stack', stack'.length = 25440 →
      (∀ r : Fin 4, (stack'.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 =
        (stack.drop (2400 + 512 * r.1)).take 512) →
      (∀ lo n,
        kgDisjointRange lo n 4448 8 = true →
        kgDisjointRange lo n 21080 512 = true →
        kgDisjointRange lo n 23504 520 = true →
        (∀ r : Fin 4, kgDisjointRange lo n (10704 + 2048 * r.1 + 512 * c.1) 512 = true) →
        (stack'.drop lo).take n = (stack.drop lo).take n) →
      (ptsTo (ab 0) .full stack' ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
        if c.1 < 3 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 4 (b4EntryArgs (ab 0) envCtx (c.1 + 1)) []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 153 (b153Args (ab 0)) []) :
    (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 149 ((b149EntrySArgsRaw (BitVec.ofNat 64 c.1) 0#64 4#64).map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) [] := by
  refine wp_writeback_3calls hAlign hBase hMemcpy (blkId := 149) (nextB := 150) (s0 := 22) (s1 := 31) (s2 := 41)
    (src1 := 2400) (dst3 := 10704 + 512 * c.1) (wr0 := []) (isCondFalse := true)
    rfl hLen (by omega) (by omega) (by omega) (by omega) (by omega) rfl
    (fun r0 r1 r2 st1 st2 st3 => wb_b149_ok (ab 0) envCtx c r0 r1 r2 stack st1 st2 st3) fun st1 hL1 hR0_1 hP1 => ?_
  refine wp_writeback_3calls hAlign hBase hMemcpy (blkId := 150) (nextB := 151) (s0 := 14) (s1 := 23) (s2 := 33)
    (src1 := 2912) (dst3 := 12752 + 512 * c.1) (wr0 := []) (isCondFalse := true)
    rfl hL1 (by omega) (by omega) (by omega) (by omega) (by omega) rfl
    (fun r0 r1 r2 st2a st2b st2c => wb_b150_ok (ab 0) envCtx c r0 r1 r2 st1 st2a st2b st2c) fun st2 hL2 hR1_2 hP2 => ?_
  refine wp_writeback_3calls hAlign hBase hMemcpy (blkId := 151) (nextB := 152) (s0 := 18) (s1 := 27) (s2 := 37)
    (src1 := 3424) (dst3 := 14800 + 512 * c.1) (wr0 := [(4448, 8)]) (isCondFalse := true)
    rfl hL2 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    (fun r0 r1 r2 st3a st3b st3c => wb_b151_ok (ab 0) envCtx c r0 r1 r2 st2 st3a st3b st3c) fun st3 hL3 hR2_3 hP3 => ?_
  refine wp_writeback_3calls hAlign hBase hMemcpy (blkId := 152) (nextB := 3) (s0 := 9) (s1 := 18) (s2 := 29)
    (src1 := 3936) (dst3 := 16848 + 512 * c.1) (wr0 := []) (isCondFalse := false)
    rfl hL3 (by omega) (by omega) (by omega) (by omega) (by omega) rfl
    (fun r0 r1 r2 st4a st4b st4c => wb_b152_ok (ab 0) envCtx c r0 r1 r2 st3 st4a st4b st4c) fun st4 hL4 hR3_4 hP4 => ?_
  have hPres : ∀ lo n, kgDisjointRange lo n 4448 8 = true → kgDisjointRange lo n 21080 512 = true →
      kgDisjointRange lo n 23504 520 = true →
      (∀ r : Fin 4, kgDisjointRange lo n (10704 + 2048 * r.1 + 512 * c.1) 512 = true) →
      (st4.drop lo).take n = (stack.drop lo).take n := fun lo n d4448 d21 d23 dRows =>
    (hP4 lo n rfl d21 d23 (by simpa using dRows 3)).trans
      ((hP3 lo n (by simpa [allDisjoint] using d4448) d21 d23 (by simpa using dRows 2)).trans
        ((hP2 lo n rfl d21 d23 (by simpa using dRows 1)).trans (hP1 lo n rfl d21 d23 (by simpa using dRows 0))))
  have hD : ∀ a b n1 n2, a + n1 ≤ b ∨ b + n2 ≤ a → kgDisjointRange a n1 b n2 = true :=
    fun _ _ _ _ h => (MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr h
  have hRows : ∀ r : Fin 4, (st4.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 = (stack.drop (2400 + 512 * r.1)).take 512 := by
    intro r; fin_cases r <;> dsimp only
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact (hP4 _ 512 rfl (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega))).trans
        ((hP3 _ 512 (by simpa [allDisjoint] using hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega))).trans
          ((hP2 _ 512 rfl (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega))).trans hR0_1))
    · simp only [Nat.mul_one]
      have h1 := hR1_2.trans (hP1 2912 512 rfl (by decide) (by decide) (hD _ _ _ _ (by omega)))
      exact (hP4 _ 512 rfl (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega))).trans
        ((hP3 _ 512 (by simpa [allDisjoint] using hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega))).trans h1)
    · have h2 := hR2_3.trans ((hP2 3424 512 rfl (by decide) (by decide) (hD _ _ _ _ (by omega))).trans
        (hP1 3424 512 rfl (by decide) (by decide) (hD _ _ _ _ (by omega))))
      exact (hP4 _ 512 rfl (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega))).trans h2
    · exact hR3_4.trans ((hP3 3936 512 (by decide) (by decide) (by decide) (hD _ _ _ _ (by omega))).trans
        ((hP2 3936 512 rfl (by decide) (by decide) (hD _ _ _ _ (by omega))).trans
          (hP1 3936 512 rfl (by decide) (by decide) (hD _ _ _ _ (by omega)))))
  have hPtr136' := (hPres 136 8 (by decide) (by decide) (by decide) (fun _ => hD _ _ _ _ (by omega))).trans hPtr136
  exact b3_ok c hAlign hL4 hPtr136' (hCont st4 hL4 hRows hPres)

/-! ## 8. Pure Bridges, Column Composition (`kyberKgV5_col_ok`), & Top-Level `kyberKgV5_sample_ok` -/

private theorem sampleNttLoopInit_eq_kyberInit (rho : List (BitVec 8)) {c r : Nat}
    (hc : c < 4) (_hr : r < 4) :
    SampleNttLoopDefs.shake128InitState rho ((BitVec.ofNat 64 c).truncate 8) (BitVec.ofNat 8 r) =
      KyberSampleKeccak.shake128InitState rho c r := by
  have hC : (BitVec.ofNat 64 c).truncate 8 = BitVec.ofNat 8 c := by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [hC]; unfold SampleNttLoopDefs.shake128InitState KyberSampleKeccak.shake128InitState
  apply congrArg (Array.ofFn (n := 25)); funext ⟨idx, _⟩; dsimp only
  split
  · exact KeccakNeonDefs.word64OfBytesLE_eq_packLane64 rho (8 * idx)
  · split <;> rfl

private theorem sampleMatrixWith_4_true_eq_false (rho : List (BitVec 8)) {r c : Nat}
    (hr : r < 4) (hc : c < 4) :
    ((sampleMatrixWith sampleNtt 4 rho true).getD r #[]).getD c zeroPoly =
      ((sampleMatrixWith sampleNtt 4 rho false).getD c #[]).getD r zeroPoly := by
  simp [sampleMatrixWith, Array.getD, hr, hc]

private theorem sampleMatrixPoly4_true_of_clamped256 {rho : List (BitVec 8)}
    (hrho : rho.length = 32) {r c extra : Nat} (hr : r < 4) (hc : c < 4) {hws : List (BitVec 16)}
    (hinv : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks (KyberSampleKeccak.shake128Seed rho c r) (extra + 3))) 256 hws) :
    let pBytes := (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hws).take 512
    let p16 := CryptoGames.MLKEM.bytesToPoly16 pBytes
    poly32Bytes (PolyVec128 p16) = pBytes ∧
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 3328 p16 ∧
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents p16
      (((sampleMatrixWith sampleNtt 4 rho true).getD r #[]).getD c zeroPoly) := by
  have hF := KyberSampleKeccak.sampleMatrixPoly_of_clamped256 hrho hc hr hinv
  rw [sampleMatrixWith_4_true_eq_false rho hr hc]
  exact ⟨Ntt1024FwdBase.poly32Bytes_polyVec128_bytesToPoly16 hF.1, hF.2.2.1, hF.2.2.2⟩

private theorem col_b5_b14_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {seedPtr outPtr : BitVec 64} {rho sigma : List (BitVec 8)}
    (c : Fin 4) (hAlign : (ab 0).toNat % 16 = 0) (hRhoLen : rho.length = 32)
    {stack : List (BitVec 8)}
    (hP : KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack)
    (hSpK0In : SpillsMatch stack (k0Meta.loopSpills (fun k => KeccakNeonDefs.dualLane
      (SampleNttLoopDefs.shake128InitState rho ((BitVec.ofNat 64 c.1).truncate 8) 0#8)
      (SampleNttLoopDefs.shake128InitState rho ((BitVec.ofNat 64 c.1).truncate 8) 1#8) k)))
    (hSp2352 : SpillsMatch stack [(2352, Ntt768SimdBase.simdIns8 0#128 0 ((BitVec.ofNat 64 c.1).truncate 8))])
    (hCont : ∀ stack',
      let s0_1 := keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 0)
      let s1_1 := keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 1)
      let s2_1 := keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 2)
      let s3_1 := keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 3)
      KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack' →
      (∀ lo n, kgDisjointRange lo n 288 2096 = true → (stack'.drop lo).take n = (stack.drop lo).take n) →
      SpillsMatch stack' (mkLaneSpills k0SavedIdx s0_1 s1_1) →
      SpillsMatch stack' (k1Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s2_1 s3_1 k)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 14
        ((k1Meta.exitSArgs (BitVec.ofNat 64 c.1) (fun k => KeccakNeonDefs.dualLane s2_1 s3_1 k)).map
          (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 5
      ((k0Meta.loopSArgs (BitVec.ofNat 64 c.1) (fun k => KeccakNeonDefs.dualLane
        (SampleNttLoopDefs.shake128InitState rho ((BitVec.ofNat 64 c.1).truncate 8) 0#8)
        (SampleNttLoopDefs.shake128InitState rho ((BitVec.ofNat 64 c.1).truncate 8) 1#8) k)).map
        (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  set c64 := BitVec.ofNat 64 c.1
  refine k0_bufReaches c64 _ _ stack hP.len_eq hSpK0In fun st1 hL1 hPr1 hK0Ex1 => ?_
  have hP1 := kgPrologueStack_preserved hL1 (hPr1 0 160 (by decide)) (hPr1 192 80 (by decide)) (hPr1 20944 64 (by decide)) hP
  have hSp2352_1 : SpillsMatch st1 [(2352, Ntt768SimdBase.simdIns8 0#128 0 (c64.truncate 8))] :=
    spillsMatch_preserved hPr1 (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; dsimp only; decide) hSp2352
  refine b9_bufReaches c64 hAlign _ _ hP1 hSp2352_1 hK0Ex1 fun st2 hL2 hPr2 hK0Sv2 hK1In2 => ?_
  refine k1_bufReaches c64 _ _ st2 hL2 hK1In2 fun st3 hL3 hPr3 hK1Ex3 => ?_
  have hPresAll : ∀ lo n, kgDisjointRange lo n 288 2096 = true → (st3.drop lo).take n = (stack.drop lo).take n := fun lo n hD =>
    let hBox : allDisjoint [(288, 2096)] lo n = true := by simpa [allDisjoint] using hD
    (hPr3 lo n (allDisjoint_of_clobInBoxes (by decide) hBox)).trans
      ((hPr2 lo n (allDisjoint_of_clobInBoxes (by decide) hBox)).trans
        (hPr1 lo n (allDisjoint_of_clobInBoxes (by decide) hBox)))
  have hP3 := kgPrologueStack_preserved hL3 (hPresAll 0 160 (by decide)) (hPresAll 192 80 (by decide)) (hPresAll 20944 64 (by decide)) hP
  have hK0Sv3 : SpillsMatch st3 (mkLaneSpills k0SavedIdx
      (keccakF1600 (SampleNttLoopDefs.shake128InitState rho (c64.truncate 8) 0#8))
      (keccakF1600 (SampleNttLoopDefs.shake128InitState rho (c64.truncate 8) 1#8))) :=
    spillsMatch_preserved hPr3 (fun _ hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (by decide : ∀ x ∈ k0SavedIdx, allDisjoint k1Meta.wrSlots x.1 16 = true) q hq) hK0Sv2
  have hAbs : ∀ r < 4, keccakF1600 (SampleNttLoopDefs.shake128InitState rho (c64.truncate 8) (BitVec.ofNat 8 r)) =
      keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 r) := fun r hr => by
    rw [sampleNttLoopInit_eq_kyberInit rho c.2 hr, KyberSampleKeccak.keccakF1600_shake128InitState hRhoLen]
  rw [hAbs 0 (by omega), hAbs 1 (by omega)] at hK0Sv3
  rw [hAbs 2 (by omega), hAbs 3 (by omega)] at hK1Ex3 ⊢
  exact hCont st3 hP3 hPresAll hK0Sv3 hK1Ex3

private def colSafeBoxes : List (Nat × Nat) :=
  [(160, 32), (272, 4288), (21072, 3104), (25040, 32)]

private theorem col_b15_b149_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {seedPtr outPtr : BitVec 64} {rho sigma : List (BitVec 8)}
    (c : Fin 4) (hAlign : (ab 0).toNat % 16 = 0) (hRhoLen : rho.length = 32) {W : Nat}
    (hW : ∀ r < 4, 256 ≤ (parseRej12Candidates (shake128FirstBlocks (KyberSampleKeccak.shake128Seed rho c.1 r) (W + 3))).length)
    {stack : List (BitVec 8)}
    (hP : KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack)
    (hZeroBuf : (stack.drop 2384).take 2176 = List.replicate 2176 0#8)
    (hZeroCnt : (stack.drop 25040).take 32 = List.replicate 32 0#8)
    (hSpK0 : SpillsMatch stack (mkLaneSpills k0SavedIdx
      (keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 0))
      (keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 1))))
    (hSpK1 : SpillsMatch stack (mkLaneSpills k1SavedIdx
      (keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 2))
      (keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 3))))
    (hSpK2In : SpillsMatch stack (k2Meta.loopSpills (fun k => KeccakNeonDefs.dualLane
      (keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 0))
      (keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 1)) k)))
    (hCont : ∀ (col16 : Fin 4 → Poly16) (stack' : List (BitVec 8)),
      KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack' →
      (stack'.drop 10704).take 8192 = (stack.drop 10704).take 8192 →
      (∀ r : Fin 4, (stack'.drop (2400 + 512 * r.1)).take 512 = poly32Bytes (PolyVec128 (col16 r))) →
      (∀ r : Fin 4, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 3328 (col16 r) ∧
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (col16 r) (((sampleMatrixWith sampleNtt 4 rho true).getD r.1 #[]).getD c.1 zeroPoly)) →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 149
        ((b149EntrySArgsRaw (BitVec.ofNat 64 c.1) 0#64 4#64).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stack' :: kgRoBufCells envCtx) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 15
      ((k2Meta.loopSArgs (BitVec.ofNat 64 c.1) (fun k => KeccakNeonDefs.dualLane
        (keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 0))
        (keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 1)) k)).map
        (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
      rs (BufCell.init (ab 0) .full stack :: kgRoBufCells envCtx) arm64BufRawSem := by
  set c64 := BitVec.ofNat 64 c.1
  set sd0 := KyberSampleKeccak.shake128Seed rho c.1 0; set sd1 := KyberSampleKeccak.shake128Seed rho c.1 1
  set sd2 := KyberSampleKeccak.shake128Seed rho c.1 2; set sd3 := KyberSampleKeccak.shake128Seed rho c.1 3
  set s0_1 := keccakAbsorb 21 0x1f#8 sd0; set s1_1 := keccakAbsorb 21 0x1f#8 sd1
  set s2_1 := keccakAbsorb 21 0x1f#8 sd2; set s3_1 := keccakAbsorb 21 0x1f#8 sd3
  -- 1..7: k2 → b19 → k3 → b24 → k4 → b29 → k5
  refine k2_bufReaches c64 s0_1 s1_1 stack hP.len_eq hSpK2In fun st1 hL1 hPr1 hK2Ex1 => ?_
  refine b19_bufReaches c64 hAlign (keccakF1600 s0_1) (keccakF1600 s1_1) hL1 hK2Ex1 fun st2 hL2 hPr2 hK2Filt2 => ?_
  have hK2Sv2 : SpillsMatch st2 (mkLaneSpills k2SavedIdx (keccakF1600 s0_1) (keccakF1600 s1_1)) := by
    have hCov : ∀ q ∈ k2SavedIdx, q ∈ k2SavedIdx.filter (fun p => p.1 != 1216 && p.1 != 1232 && p.1 != 1248) ∨
        (q ∈ k2Meta.exitSpillIdx ∧ allDisjoint b19WrSlots q.1 16 = true) := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases hCov q hq with hNew | ⟨hEx, hD⟩
    · exact hK2Filt2 _ (List.mem_map.mpr ⟨q, hNew, rfl⟩)
    · have ⟨hF, hE⟩ := hK2Ex1 _ (List.mem_map.mpr ⟨q, hEx, rfl⟩); exact ⟨hF, (hPr2 q.1 16 hD).trans hE⟩
  refine k3_bufReaches c64 (keccakF1600 s0_1) (keccakF1600 s1_1) st2 hL2 (spillsMatch_nil _) fun st3 hL3 hPr3 hK3Ex3 => ?_
  have hK1Sv3 : SpillsMatch st3 (mkLaneSpills k1SavedIdx s2_1 s3_1) := by
    have hD : ∀ q ∈ k1SavedIdx, allDisjoint k2Meta.wrSlots q.1 16 = true ∧ allDisjoint b19WrSlots q.1 16 = true ∧ allDisjoint k3Meta.wrSlots q.1 16 = true := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have ⟨d1, d2, d3⟩ := hD q hq
    have ⟨hF, hE⟩ := hSpK1 _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact ⟨hF, (hPr3 q.1 16 d3).trans ((hPr2 q.1 16 d2).trans ((hPr1 q.1 16 d1).trans hE))⟩
  refine b24_bufReaches c64 hAlign (keccakF1600 (keccakF1600 s0_1)) (keccakF1600 (keccakF1600 s1_1)) s2_1 s3_1 hL3 hK3Ex3 hK1Sv3 fun st4 hL4 hPr4 hK3Sv4 hK4In4 => ?_
  refine k4_bufReaches c64 s2_1 s3_1 st4 hL4 hK4In4 fun st5 hL5 hPr5 hK4Ex5 => ?_
  refine b29_bufReaches c64 hAlign (keccakF1600 s2_1) (keccakF1600 s3_1) hL5 hK4Ex5 fun st6 hL6 hPr6 hK4Filt6 hK5In6 => ?_
  have hK4Sv6 : SpillsMatch st6 (mkLaneSpills k4SavedIdx (keccakF1600 s2_1) (keccakF1600 s3_1)) := by
    have hCov : ∀ q ∈ k4SavedIdx, q ∈ k4SavedIdx.filter (fun p => p.1 != 1200) ∨ (q ∈ k4Meta.exitSpillIdx ∧ allDisjoint b29WrSlots q.1 16 = true) := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rcases hCov q hq with hNew | ⟨hEx, hD⟩
    · exact hK4Filt6 _ (List.mem_map.mpr ⟨q, hNew, rfl⟩)
    · have ⟨hF, hE⟩ := hK4Ex5 _ (List.mem_map.mpr ⟨q, hEx, rfl⟩); exact ⟨hF, (hPr6 q.1 16 hD).trans hE⟩
  refine k5_bufReaches c64 (keccakF1600 s2_1) (keccakF1600 s3_1) st6 hL6 hK5In6 fun st7 hL7 hPr7 hK5Ex7 => ?_
  have hPres07 : ∀ lo n, allDisjoint k2Meta.wrSlots lo n = true → allDisjoint b19WrSlots lo n = true →
      allDisjoint k3Meta.wrSlots lo n = true → allDisjoint b24WrSlots lo n = true →
      allDisjoint k4Meta.wrSlots lo n = true → allDisjoint b29WrSlots lo n = true →
      allDisjoint k5Meta.wrSlots lo n = true → (st7.drop lo).take n = (stack.drop lo).take n :=
    fun lo n d1 d2 d3 d4 d5 d6 d7 =>
      (hPr7 lo n d7).trans ((hPr6 lo n d6).trans ((hPr5 lo n d5).trans ((hPr4 lo n d4).trans ((hPr3 lo n d3).trans ((hPr2 lo n d2).trans (hPr1 lo n d1))))))
  have hSafe07 : ∀ lo n, allDisjoint colSafeBoxes lo n = true → (st7.drop lo).take n = (stack.drop lo).take n := fun lo n hS =>
    hPres07 lo n (allDisjoint_of_clobInBoxes (by decide) hS) (allDisjoint_of_clobInBoxes (by decide) hS)
      (allDisjoint_of_clobInBoxes (by decide) hS) (allDisjoint_of_clobInBoxes (by decide) hS)
      (allDisjoint_of_clobInBoxes (by decide) hS) (allDisjoint_of_clobInBoxes (by decide) hS)
      (allDisjoint_of_clobInBoxes (by decide) hS)
  have hP7 := kgPrologueStack_preserved hL7 (hSafe07 0 160 rfl) (hSafe07 192 80 rfl) (hSafe07 20944 64 rfl) hP
  have hK0_7 : SpillsMatch st7 (mkLaneSpills (k0SavedIdx.filter fun p => p.2 < 21) s0_1 s1_1) := by
    have hD : ∀ q ∈ (k0SavedIdx.filter fun p => p.2 < 21), q ∈ k0SavedIdx ∧
        allDisjoint k2Meta.wrSlots q.1 16 = true ∧ allDisjoint b19WrSlots q.1 16 = true ∧ allDisjoint k3Meta.wrSlots q.1 16 = true ∧
        allDisjoint b24WrSlots q.1 16 = true ∧ allDisjoint k4Meta.wrSlots q.1 16 = true ∧ allDisjoint b29WrSlots q.1 16 = true ∧
        allDisjoint k5Meta.wrSlots q.1 16 = true := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have ⟨hM, d1, d2, d3, d4, d5, d6, d7⟩ := hD q hq
    have ⟨hF, hE⟩ := hSpK0 _ (List.mem_map.mpr ⟨q, hM, rfl⟩)
    exact ⟨hF, (hPres07 q.1 16 d1 d2 d3 d4 d5 d6 d7).trans hE⟩
  have hK1_7 : SpillsMatch st7 (mkLaneSpills (k1SavedIdx.filter fun p => p.2 < 21) s2_1 s3_1) := by
    have hD : ∀ q ∈ (k1SavedIdx.filter fun p => p.2 < 21), q ∈ k1SavedIdx ∧
        allDisjoint k2Meta.wrSlots q.1 16 = true ∧ allDisjoint b19WrSlots q.1 16 = true ∧ allDisjoint k3Meta.wrSlots q.1 16 = true ∧
        allDisjoint b24WrSlots q.1 16 = true ∧ allDisjoint k4Meta.wrSlots q.1 16 = true ∧ allDisjoint b29WrSlots q.1 16 = true ∧
        allDisjoint k5Meta.wrSlots q.1 16 = true := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have ⟨hM, d1, d2, d3, d4, d5, d6, d7⟩ := hD q hq
    have ⟨hF, hE⟩ := hSpK1 _ (List.mem_map.mpr ⟨q, hM, rfl⟩)
    exact ⟨hF, (hPres07 q.1 16 d1 d2 d3 d4 d5 d6 d7).trans hE⟩
  have hK2_7 : SpillsMatch st7 (mkLaneSpills k2SavedIdx (keccakF1600 s0_1) (keccakF1600 s1_1)) := by
    have hD : ∀ q ∈ k2SavedIdx, allDisjoint k3Meta.wrSlots q.1 16 = true ∧ allDisjoint b24WrSlots q.1 16 = true ∧
        allDisjoint k4Meta.wrSlots q.1 16 = true ∧ allDisjoint b29WrSlots q.1 16 = true ∧ allDisjoint k5Meta.wrSlots q.1 16 = true := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have ⟨d3, d4, d5, d6, d7⟩ := hD q hq
    have ⟨hF, hE⟩ := hK2Sv2 _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact ⟨hF, (hPr7 q.1 16 d7).trans ((hPr6 q.1 16 d6).trans ((hPr5 q.1 16 d5).trans ((hPr4 q.1 16 d4).trans ((hPr3 q.1 16 d3).trans hE))))⟩
  have hK3_7 : SpillsMatch st7 (mkLaneSpills k3SavedIdx (keccakF1600 (keccakF1600 s0_1)) (keccakF1600 (keccakF1600 s1_1))) := by
    have hD : ∀ q ∈ k3SavedIdx, allDisjoint k4Meta.wrSlots q.1 16 = true ∧ allDisjoint b29WrSlots q.1 16 = true ∧ allDisjoint k5Meta.wrSlots q.1 16 = true := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have ⟨d5, d6, d7⟩ := hD q hq
    have ⟨hF, hE⟩ := hK3Sv4 _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact ⟨hF, (hPr7 q.1 16 d7).trans ((hPr6 q.1 16 d6).trans ((hPr5 q.1 16 d5).trans hE))⟩
  have hK4_7 : SpillsMatch st7 (mkLaneSpills k4SavedIdx (keccakF1600 s2_1) (keccakF1600 s3_1)) :=
    spillsMatch_preserved hPr7 (fun _ hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (by decide : ∀ x ∈ k4SavedIdx, allDisjoint k5Meta.wrSlots x.1 16 = true) q hq) hK4Sv6
  -- 8. squeeze3 (b34 -> b43)
  refine squeeze3_bufReaches c64 hAlign s0_1 s1_1 s2_1 s3_1
    (keccakF1600 s0_1) (keccakF1600 s1_1) (keccakF1600 (keccakF1600 s0_1)) (keccakF1600 (keccakF1600 s1_1))
    (keccakF1600 s2_1) (keccakF1600 s3_1) (keccakF1600 (keccakF1600 s2_1)) (keccakF1600 (keccakF1600 s3_1))
    hP7 hK0_7 hK1_7 hK2_7 hK3_7 hK4_7 hK5Ex7 fun st8 hL8 hPr8 hK3_8 hK5_8 hSq0 hSq1 hSq2 hSq3 => ?_
  rw [KyberSampleKeccak.shake128FirstBlocks_three_of_absorb (s := s0_1) rfl] at hSq0
  rw [KyberSampleKeccak.shake128FirstBlocks_three_of_absorb (s := s1_1) rfl] at hSq1
  rw [KyberSampleKeccak.shake128FirstBlocks_three_of_absorb (s := s2_1) rfl] at hSq2
  rw [KyberSampleKeccak.shake128FirstBlocks_three_of_absorb (s := s3_1) rfl] at hSq3
  have hSafe08 : ∀ lo n, allDisjoint colSafeBoxes lo n = true → (st8.drop lo).take n = (stack.drop lo).take n :=
    fun lo n hS => (hPr8 lo n (allDisjoint_of_clobInBoxes (by decide) hS)).trans (hSafe07 lo n hS)
  -- 9. rej1 (b43 -> b81)
  refine rej1_bufReaches c64
    (fun k => KeccakNeonDefs.dualLane (keccakF1600 (keccakF1600 s0_1)) (keccakF1600 (keccakF1600 s1_1)) k)
    (fun k => KeccakNeonDefs.dualLane (keccakF1600 (keccakF1600 s2_1)) (keccakF1600 (keccakF1600 s3_1)) k)
    hL8 ((hPr8 2384 2176 rfl).trans ((hPres07 2384 2176 rfl rfl rfl rfl rfl rfl rfl).trans hZeroBuf))
    ((hPr8 25040 32 rfl).trans ((hPres07 25040 32 rfl rfl rfl rfl rfl rfl rfl).trans hZeroCnt))
    (by rw [← hSq0]; simp [hL8]) (by rw [← hSq1]; simp [hL8]) (by rw [← hSq2]; simp [hL8]) (by rw [← hSq3]; simp [hL8])
    hSq0 hSq1 hSq2 hSq3 fun d0 d1 d2 d3 hws0 hws1 hws2 hws3 st9 hR0 hR1 hR2 hR3 hL9
      hP0_9 hP1_9 hP2_9 hP3_9 hC0_9 hC1_9 hC2_9 hC3_9 hD9 => ?_
  have hSafe09 : ∀ lo n, allDisjoint colSafeBoxes lo n = true → (st9.drop lo).take n = (stack.drop lo).take n := fun lo n hS => by
    have hDr := allDisjoint_of_clobInBoxes (by decide : clobInBoxes [(2384, 2176), (25040, 32)] colSafeBoxes = true) hS
    simp only [allDisjoint, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hDr
    exact (hD9 lo n hDr.1 hDr.2).trans (hSafe08 lo n hS)
  have hK3_9 : SpillsMatch st9 (mkLaneSpills k3SavedIdx (keccakF1600 (keccakF1600 s0_1)) (keccakF1600 (keccakF1600 s1_1))) := by
    have hD : ∀ q ∈ k3SavedIdx, kgDisjointRange q.1 16 2384 2176 = true ∧ kgDisjointRange q.1 16 25040 32 = true := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have ⟨d1, d2⟩ := hD q hq
    have ⟨hF, hE⟩ := hK3_8 _ (List.mem_map.mpr ⟨q, hq, rfl⟩); exact ⟨hF, (hD9 q.1 16 d1 d2).trans hE⟩
  have hK5_9 : SpillsMatch st9 (mkLaneSpills k5SavedIdx (keccakF1600 (keccakF1600 s2_1)) (keccakF1600 (keccakF1600 s3_1))) := by
    have hD : ∀ q ∈ k5SavedIdx, kgDisjointRange q.1 16 2384 2176 = true ∧ kgDisjointRange q.1 16 25040 32 = true := by decide
    intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have ⟨d1, d2⟩ := hD q hq
    have ⟨hF, hE⟩ := hK5_8 _ (List.mem_map.mpr ⟨q, hq, rfl⟩); exact ⟨hF, (hD9 q.1 16 d1 d2).trans hE⟩
  -- Shared continuation at b144: compact and invoke hCont
  have hAt144 : ∀ (extra' : Nat) (hw0 hw1 hw2 hw3 : List (BitVec 16)) (stF : List (BitVec 8)),
      stF.length = 25440 →
      (∀ lo n, allDisjoint colSafeBoxes lo n = true → (stF.drop lo).take n = (stack.drop lo).take n) →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks sd0 (extra' + 3))) 256 hw0 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks sd1 (extra' + 3))) 256 hw1 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks sd2 (extra' + 3))) 256 hw2 →
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks sd3 (extra' + 3))) 256 hw3 →
      (stF.drop 2384).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hw0 →
      (stF.drop 2928).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hw1 →
      (stF.drop 3472).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hw2 →
      (stF.drop 4016).take 544 = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hw3 →
      BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop 144
        ((b144EntrySArgs c64).map (ExtVal.eval (kgBasesFn (ab 0) envCtx)))
        rs (BufCell.init (ab 0) .full stF :: kgRoBufCells envCtx) arm64BufRawSem := by
    intro extra' hw0 hw1 hw2 hw3 stF hLF hSF hC0 hC1 hC2 hC3 hQ0 hQ1 hQ2 hQ3
    have hPF := kgPrologueStack_preserved hLF (hSF 0 160 rfl) (hSF 192 80 rfl) (hSF 20944 64 rfl) hP
    refine compact_b144_b148_bufReaches c64 hAlign hLF hPF.cst_64 fun stC hLC hPC hCp0 hCp1 hCp2 hCp3 => ?_
    have hSC : ∀ lo n, allDisjoint colSafeBoxes lo n = true → (stC.drop lo).take n = (stack.drop lo).take n := fun lo n hS =>
      (hPC lo n (by simpa [allDisjoint] using allDisjoint_of_clobInBoxes (by decide : clobInBoxes [(2384, 2072)] colSafeBoxes = true) hS)).trans (hSF lo n hS)
    have hP0 := sampleMatrixPoly4_true_of_clamped256 hRhoLen (by omega : 0 < 4) c.2 hC0
    have hP1 := sampleMatrixPoly4_true_of_clamped256 hRhoLen (by omega : 1 < 4) c.2 hC1
    have hP2 := sampleMatrixPoly4_true_of_clamped256 hRhoLen (by omega : 2 < 4) c.2 hC2
    have hP3 := sampleMatrixPoly4_true_of_clamped256 hRhoLen (by omega : 3 < 4) c.2 hC3
    let col16 : Fin 4 → Poly16 := fun r => match r.1 with
      | 0 => CryptoGames.MLKEM.bytesToPoly16 ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hw0).take 512)
      | 1 => CryptoGames.MLKEM.bytesToPoly16 ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hw1).take 512)
      | 2 => CryptoGames.MLKEM.bytesToPoly16 ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hw2).take 512)
      | _ => CryptoGames.MLKEM.bytesToPoly16 ((LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec.packHalfwordsLE hw3).take 512)
    have hTake512 : ∀ {l1 l2 : List (BitVec 8)}, l1.take 544 = l2 → l1.take 512 = l2.take 512 := fun h => by
      rw [← h, List.take_take, Nat.min_eq_left (by omega)]
    refine hCont col16 stC (kgPrologueStack_preserved hLC (hSC 0 160 rfl) (hSC 192 80 rfl) (hSC 20944 64 rfl) hP) (hSC 10704 8192 rfl) ?_ ?_
    · intro r; fin_cases r <;> dsimp only [col16]
      · exact hCp0.trans ((hTake512 hQ0).trans hP0.1.symm)
      · exact hCp1.trans ((hTake512 hQ1).trans hP1.1.symm)
      · exact hCp2.trans ((hTake512 hQ2).trans hP2.1.symm)
      · exact hCp3.trans ((hTake512 hQ3).trans hP3.1.symm)
    · intro r; fin_cases r <;> dsimp only [col16]
      · exact ⟨hP0.2.1, hP0.2.2⟩
      · exact ⟨hP1.2.1, hP1.2.2⟩
      · exact ⟨hP2.2.1, hP2.2.2⟩
      · exact ⟨hP3.2.1, hP3.2.2⟩
  -- 10. clamp1 (b81 -> b144 / b88)
  refine clamp1_bufReaches c64 hAlign
    (keccakF1600 (keccakF1600 s0_1)) (keccakF1600 (keccakF1600 s1_1))
    (keccakF1600 (keccakF1600 s2_1)) (keccakF1600 (keccakF1600 s3_1))
    hR0 hR1 hR2 hR3 hL9 hK3_9 hK5_9 hC0_9 hC1_9 hC2_9 hC3_9 ?_ ?_
  · intro st10 hL10 hPr10 hCl0 hCl1 hCl2 hCl3
    exact hAt144 0 hws0 hws1 hws2 hws3 st10 hL10
      (fun lo n hS => (hPr10 lo n (allDisjoint_of_clobInBoxes (by decide) hS)).trans (hSafe09 lo n hS))
      hCl0 hCl1 hCl2 hCl3
      ((hPr10 2384 544 rfl).trans hP0_9) ((hPr10 2928 544 rfl).trans hP1_9)
      ((hPr10 3472 544 rfl).trans hP2_9) ((hPr10 4016 544 rfl).trans hP3_9)
  · intro st10 hL10 hPr10 hOr hCl0 hCl1 hCl2 hCl3 hC0_10 hC1_10 hC2_10 hC3_10
    have hS10 : ∀ lo n, allDisjoint colSafeBoxes lo n = true → (st10.drop lo).take n = (stack.drop lo).take n :=
      fun lo n hS => (hPr10 lo n (allDisjoint_of_clobInBoxes (by decide) hS)).trans (hSafe09 lo n hS)
    have hK3_10 : SpillsMatch st10 (mkLaneSpills k3SavedIdx (keccakPermuteN (0 + 2) s0_1) (keccakPermuteN (0 + 2) s1_1)) :=
      spillsMatch_preserved hPr10 (fun _ hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (by decide : ∀ x ∈ k3SavedIdx, allDisjoint b81WrBoxes x.1 16 = true) q hq) hK3_9
    have hK5_10 : SpillsMatch st10 (mkLaneSpills k5RefillInIdx (keccakPermuteN (0 + 2) s2_1) (keccakPermuteN (0 + 2) s3_1)) := by
      have hSub : ∀ q ∈ k5RefillInIdx, q ∈ k5SavedIdx ∧ allDisjoint b81WrBoxes q.1 16 = true := by decide
      intro _ hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have ⟨hM, hD⟩ := hSub q hq
      have ⟨hF, hE⟩ := hK5_9 _ (List.mem_map.mpr ⟨q, hM, rfl⟩); exact ⟨hF, (hPr10 q.1 16 hD).trans hE⟩
    have hP2_eq : ∀ s : KeccakState, keccakF1600 (keccakF1600 s) = keccakPermuteN (0 + 2) s := fun _ => rfl
    rw [hP2_eq s0_1, hP2_eq s1_1, hP2_eq s2_1, hP2_eq s3_1]
    refine refill_loop_bufReaches c64 hAlign (hW 0 (by omega)) (hW 1 (by omega)) (hW 2 (by omega)) (hW 3 (by omega))
      W 0 (by omega) _ _ _ _ hws0 hws1 hws2 hws3 st10 hOr hCl0 hCl1 hCl2 hCl3 hL10 hK3_10 hK5_10
      ((hPr10 2384 544 rfl).trans hP0_9) ((hPr10 2928 544 rfl).trans hP1_9)
      ((hPr10 3472 544 rfl).trans hP2_9) ((hPr10 4016 544 rfl).trans hP3_9)
      hC0_10 hC1_10 hC2_10 hC3_10 fun extra' hw0 hw1 hw2 hw3 stF hLF hRF hCl0' hCl1' hCl2' hCl3' hQ0 hQ1 hQ2 hQ3 =>
        hAt144 extra' hw0 hw1 hw2 hw3 stF hLF
          (fun lo n hS => (hRF lo n (allDisjoint_of_clobInBoxes (by decide) hS)).trans (hS10 lo n hS))
          hCl0' hCl1' hCl2' hCl3' hQ0 hQ1 hQ2 hQ3

private theorem kyberKgV5_col_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {seedPtr outPtr : BitVec 64} {rho sigma : List (BitVec 8)} (c : Fin 4)
    (hAlign : (ab 0).toNat % 16 = 0) (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hMemset : KyberKgSampleMemsetOk envCtx) (hMemcpy : KyberKgSampleMemcpyOk envCtx)
    (hRhoLen : rho.length = 32) (hColTerm : KyberKeyGenSampleBase.Col4Terminates rho c.1)
    {stack : List (BitVec 8)} (hP : KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack)
    (hCont : ∀ (col16 : Fin 4 → Poly16) (stack' : List (BitVec 8)),
      KgPrologueStack (ab 0) seedPtr outPtr rho sigma stack' →
      (∀ r : Fin 4, (stack'.drop (10704 + 2048 * r.1 + 512 * c.1)).take 512 = poly32Bytes (PolyVec128 (col16 r))) →
      (∀ r : Fin 4, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 3328 (col16 r) ∧
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (col16 r) (((sampleMatrixWith sampleNtt 4 rho true).getD r.1 #[]).getD c.1 zeroPoly)) →
      (∀ r c' : Fin 4, c' ≠ c →
        (stack'.drop (10704 + 2048 * r.1 + 512 * c'.1)).take 512 =
        (stack.drop (10704 + 2048 * r.1 + 512 * c'.1)).take 512) →
      (ptsTo (ab 0) .full stack' ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
        if c.1 < 3 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 4 (b4EntryArgs (ab 0) envCtx (c.1 + 1)) []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
            post tailPost 153 (b153Args (ab 0)) []) :
    (ptsTo (ab 0) .full stack ∗ (KyberKgSampleRoCtx envCtx ∗ F)) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 4 (b4EntryArgs (ab 0) envCtx c.1) [] := by
  rcases KyberKeyGenSampleBase.col4_extra_budget_exists hColTerm hRhoLen with ⟨W, hW⟩
  set c64 := BitVec.ofNat 64 c.1
  set s0_1 := keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 0)
  set s1_1 := keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 1)
  set s2_1 := keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 2)
  set s3_1 := keccakAbsorb 21 0x1f#8 (KyberSampleKeccak.shake128Seed rho c.1 3)
  -- 1. b4 -> b5
  refine b4_ok c.1 hAlign hBase hMemset hP fun st1 hP1 hZBuf1 hZCnt1 hMat1 hK0In1 hSp2352_1 => ?_
  -- 2. Lift Tier-1 b5..b14 -> b14
  let Stop14 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ st2,
      out = .jump 14 ((k1Meta.exitSArgs c64 (fun k => KeccakNeonDefs.dualLane s2_1 s3_1 k)).map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) [] ∧
      m' = BufCell.init (ab 0) .full st2 :: kgRoBufCells envCtx ∧
      KgPrologueStack (ab 0) seedPtr outPtr rho sigma st2 ∧
      (∀ lo n, kgDisjointRange lo n 288 2096 = true → (st2.drop lo).take n = (st1.drop lo).take n) ∧
      SpillsMatch st2 (mkLaneSpills k0SavedIdx s0_1 s1_1) ∧
      SpillsMatch st2 (k1Meta.exitSpills (fun k => KeccakNeonDefs.dualLane s2_1 s3_1 k))
  have hReach14 : BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      Stop14 5 _ [] (BufCell.init (ab 0) .full st1 :: kgRoBufCells envCtx) arm64BufRawSem :=
    col_b5_b14_bufReaches c hAlign hRhoLen hP1 hK0In1 hSp2352_1 fun st2 hP2 hPr2 hK0_2 hK1_2 =>
      BufReachesAux.done _ _ _ _ ⟨st2, rfl, rfl, hP2, hPr2, hK0_2, hK1_2⟩
  refine lift_bufReaches_to_kept25440 hReach14 ?_ (fun _ _ _ ⟨_, h, _⟩ => nomatch h)
  intro nb nvs nrs m' ⟨st2, hJ, hM, hP2, hPr2, hK0_2, hK1_2⟩; cases hJ; subst hM
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (interpBufMem_with_ro_inv (ab 0) envCtx st2)) ?_
  refine AtomSep.Entails.trans (by sep_perm) ?_
  -- 3. b14 -> b15
  refine b14_ok c64 hAlign hBase hMemset s0_1 s1_1 s2_1 s3_1 hP2.len_eq hK0_2 hK1_2 fun st3 hL3 hPr3 hK0_3 hK1_3 hK2In_3 => ?_
  have hP3 := kgPrologueStack_preserved hL3 (hPr3 0 160 rfl rfl rfl) (hPr3 192 80 rfl rfl rfl) (hPr3 20944 64 rfl rfl rfl) hP2
  have hZBuf3 := (hPr3 2384 2176 rfl rfl rfl).trans ((hPr2 2384 2176 rfl).trans hZBuf1)
  have hZCnt3 := (hPr3 25040 32 rfl rfl rfl).trans ((hPr2 25040 32 rfl).trans hZCnt1)
  have hMat3 := (hPr3 10704 8192 rfl rfl rfl).trans ((hPr2 10704 8192 rfl).trans hMat1)
  -- 4. Lift Tier-1 b15..b149 -> b149
  let Stop149 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ (col16 : Fin 4 → Poly16) (st4 : List (BitVec 8)),
      out = .jump 149 ((b149EntrySArgsRaw c64 0#64 4#64).map (ExtVal.eval (kgBasesFn (ab 0) envCtx))) [] ∧
      m' = BufCell.init (ab 0) .full st4 :: kgRoBufCells envCtx ∧
      KgPrologueStack (ab 0) seedPtr outPtr rho sigma st4 ∧
      (st4.drop 10704).take 8192 = (st3.drop 10704).take 8192 ∧
      (∀ r : Fin 4, (st4.drop (2400 + 512 * r.1)).take 512 = poly32Bytes (PolyVec128 (col16 r))) ∧
      (∀ r : Fin 4, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyBounded16 3328 (col16 r) ∧
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul.PolyRepresents (col16 r) (((sampleMatrixWith sampleNtt 4 rho true).getD r.1 #[]).getD c.1 zeroPoly))
  have hReach149 : BufReaches (promoteFn mlkemV5KyberKg_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      Stop149 15 _ [] (BufCell.init (ab 0) .full st3 :: kgRoBufCells envCtx) arm64BufRawSem :=
    col_b15_b149_bufReaches c hAlign hRhoLen hW hP3 hZBuf3 hZCnt3 hK0_3 hK1_3 hK2In_3
      fun col16 st4 hP4 hMat4 hPolys4 hRep4 => BufReachesAux.done _ _ _ _ ⟨col16, st4, rfl, rfl, hP4, hMat4, hPolys4, hRep4⟩
  refine lift_bufReaches_to_kept25440 hReach149 ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h)
  intro nb nvs nrs m' ⟨col16, st4, hJ, hM, hP4, hMat4, hPolys4, hRep4⟩; cases hJ; subst hM
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (interpBufMem_with_ro_inv (ab 0) envCtx st4)) ?_
  refine AtomSep.Entails.trans (by sep_perm) ?_
  -- 5. Writeback b149..b152 + latch b3 -> b4 (c+1) / b153
  refine writeback_b149_b152_b3_ok c hAlign hBase hMemcpy hP4.len_eq hP4.ptr_136 fun st5 hL5 hRows5 hPr5 => ?_
  have hD : ∀ a b n1 n2, a + n1 ≤ b ∨ b + n2 ≤ a → kgDisjointRange a n1 b n2 = true :=
    fun _ _ _ _ h => (MlKemV5SymEngine.disjointRange_iff _ _ _ _).mpr h
  have hP5 := kgPrologueStack_preserved hL5
    (hPr5 0 160 rfl rfl rfl (fun _ => hD _ _ _ _ (by omega)))
    (hPr5 192 80 rfl rfl rfl (fun _ => hD _ _ _ _ (by omega)))
    (hPr5 20944 64 rfl rfl rfl (fun _ => hD _ _ _ _ (by omega))) hP4
  have hOtherCols5 : ∀ r c' : Fin 4, c' ≠ c →
      (st5.drop (10704 + 2048 * r.1 + 512 * c'.1)).take 512 = (stack.drop (10704 + 2048 * r.1 + 512 * c'.1)).take 512 := by
    intro r c' hNe
    have hNeNat : c'.1 ≠ c.1 := fun h => hNe (Fin.ext h)
    have hEq4 := hPr5 (10704 + 2048 * r.1 + 512 * c'.1) 512
      (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega)) (hD _ _ _ _ (by omega))
      (fun r2 => hD _ _ _ _ (by by_cases hR : r.1 = r2.1 <;> [rw [hR]; skip] <;> omega))
    exact hEq4.trans (subSlice_of_eq (lo := 10704) (n := 8192) (by omega) (by omega) (hMat4.trans hMat3))
  exact hCont col16 st5 hP5 (fun r => (hRows5 r).trans (hPolys4 r)) hRep4 hOtherCols5

/-- Phase 1 (`b0..b152` + `b3` → `b153`) of `kyber_generate_keypair` (`mlkemV5KyberKg_l1`)
    under `keptAllocaPlan 25440`: probes and materializes the `25,440`-byte frame, computes
    `G(seed[0..32)) = rho ‖ sigma`, samples all 16 polynomials of
    `A = sampleMatrixWith sampleNtt 4 rho true` into `[10704..18896)` satisfying `Mat4Represents`,
    preserves the `[0..64)` header and `sigma` at `[20976..21008)`, and enters `b153` with
    `b153Args (ab 0)` matching `KyberKgV5NoiseS.kyberKgV5_noiseS_ok` and `KyberKgV5DotSer.kyberKgV5_dotSer_ok`. -/
public theorem kyberKgV5_sample_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {outPtr seedPtr : BitVec 64} {dqSeed : Dfrac}
    {seed : List.Vector (BitVec 8) 64} {F : SepProp}
    (hMemset : KyberKgSampleMemsetOk envCtx)
    (hMemcpy : KyberKgSampleMemcpyOk envCtx)
    (hKeccak72 : KyberKgSampleKeccak72Ok envCtx)
    (hAlign : (ab 0).toNat % 16 = 0)
    (hBase : (ab 0).toNat + 25440 ≤ 2 ^ 64)
    (hSeedBnd : seedPtr.toNat + 32 ≤ 2 ^ 64)
    (hTerm : Kyber1024KeyGenTerminates seed)
    (hCont : ∀ (aMat16 : Fin 4 → Fin 4 → Poly16) (stack : List (BitVec 8)),
      KyberKgSampleExitStack (ab 0) seedPtr outPtr seed aMat16 stack →
      (ptsTo (ab 0) .full stack ∗
        ptsTo seedPtr dqSeed (seed.toList.take 32) ∗
        KyberKgSampleRoCtx envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
          post tailPost 153 (b153Args (ab 0)) []) :
    (ptsToUninit (ab 0) 25440 ∗
      ptsTo seedPtr dqSeed (seed.toList.take 32) ∗
      KyberKgSampleRoCtx envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberKg_l1 (keptAllocaPlan 25440)
        post tailPost 0 [.int .w64 outPtr, .int .w64 seedPtr] [] := by
  set g := sha3_512List (seed.toList.take 32)
  set rho := g.take 32
  have hGLen : g.length = 64 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.sha3_512List_length _
  have hRhoLen : rho.length = 32 := by simp [rho, hGLen]
  have hMatTerm : CryptoGames.MLKEM.Shake128MatrixTerminates rho 4 := hTerm
  refine kyberKgV5_phase1A_ok hMemset hMemcpy hKeccak72 hAlign hBase hSeedBnd fun st0 => ?_
  dsimp only; intro hP0
  let F' : SepProp := ptsTo seedPtr dqSeed (seed.toList.take 32) ∗ F
  refine AtomSep.Entails.trans (by dsimp only [F']; sep_perm :
    (ptsTo (ab 0) .full st0 ∗ ptsTo seedPtr dqSeed (seed.toList.take 32) ∗ KyberKgSampleRoCtx envCtx ∗ F) ⊢
    ptsTo (ab 0) .full st0 ∗ (KyberKgSampleRoCtx envCtx ∗ F')) ?_
  refine kyberKgV5_col_ok (F := F') ⟨0, by omega⟩ hAlign hBase hMemset hMemcpy hRhoLen
    (KyberKeyGenSampleBase.col4Terminates_of_matrix hMatTerm 0 (by omega)) hP0 fun col0 st1 hP1 hEq0_1 hRep0 _ => ?_
  simp only [show (0 : Nat) < 3 by omega, ite_true]
  refine kyberKgV5_col_ok (F := F') ⟨1, by omega⟩ hAlign hBase hMemset hMemcpy hRhoLen
    (KyberKeyGenSampleBase.col4Terminates_of_matrix hMatTerm 1 (by omega)) hP1 fun col1 st2 hP2 hEq1_2 hRep1 hPres1 => ?_
  simp only [show (1 : Nat) < 3 by omega, ite_true]
  refine kyberKgV5_col_ok (F := F') ⟨2, by omega⟩ hAlign hBase hMemset hMemcpy hRhoLen
    (KyberKeyGenSampleBase.col4Terminates_of_matrix hMatTerm 2 (by omega)) hP2 fun col2 st3 hP3 hEq2_3 hRep2 hPres2 => ?_
  simp only [show (2 : Nat) < 3 by omega, ite_true]
  refine kyberKgV5_col_ok (F := F') ⟨3, by omega⟩ hAlign hBase hMemset hMemcpy hRhoLen
    (KyberKeyGenSampleBase.col4Terminates_of_matrix hMatTerm 3 (by omega)) hP3 fun col3 st4 hP4 hEq3_4 hRep3 hPres3 => ?_
  simp only [show ¬ ((3 : Nat) < 3) by omega, ite_false]
  let aMat16 : Fin 4 → Fin 4 → Poly16 := fun r c => match c.1 with | 0 => col0 r | 1 => col1 r | 2 => col2 r | _ => col3 r
  have hExit : KyberKgSampleExitStack (ab 0) seedPtr outPtr seed aMat16 st4 := {
    len := hP4.len_eq
    rhoHi := by simpa [List.drop_zero] using hP4.rho_hi
    rhoLo := hP4.rho_lo
    rhoPtr := by rw [encodeLE_w64_eq_leBytes64]; exact hP4.hdr_rhoPtr
    seedPtr_eq := by rw [encodeLE_w64_eq_leBytes64]; exact hP4.hdr_seedPtr
    outPtr_eq := by rw [encodeLE_w64_eq_leBytes64]; exact hP4.hdr_outPtr
    tHatPtr := by rw [encodeLE_w64_eq_leBytes64]; exact hP4.hdr_tHatPtr
    aMat_eq := fun r c => by
      fin_cases c <;> dsimp only [aMat16]
      · exact (hPres3 r ⟨0, by omega⟩ (by simp)).trans ((hPres2 r ⟨0, by omega⟩ (by simp)).trans ((hPres1 r ⟨0, by omega⟩ (by simp)).trans (hEq0_1 r)))
      · exact (hPres3 r ⟨1, by omega⟩ (by simp)).trans ((hPres2 r ⟨1, by omega⟩ (by simp)).trans (hEq1_2 r))
      · exact (hPres3 r ⟨2, by omega⟩ (by simp)).trans (hEq2_3 r)
      · exact hEq3_4 r
    aMat_rep := fun r c => by fin_cases c <;> dsimp only [aMat16] <;> [exact hRep0 r; exact hRep1 r; exact hRep2 r; exact hRep3 r]
    zero20944 := hP4.zero_20944
    sigma_eq := hP4.sigma_20976
  }
  exact AtomSep.Entails.trans (by dsimp only [F']; sep_perm :
    (ptsTo (ab 0) .full st4 ∗ (KyberKgSampleRoCtx envCtx ∗ F')) ⊢
    ptsTo (ab 0) .full st4 ∗ ptsTo seedPtr dqSeed (seed.toList.take 32) ∗ KyberKgSampleRoCtx envCtx ∗ F) (hCont aMat16 st4 hExit)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKgV5Sample
