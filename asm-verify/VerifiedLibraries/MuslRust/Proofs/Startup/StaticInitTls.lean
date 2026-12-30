/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
public import VerifiedLibraries.MuslRust.Proofs.Startup.CopyTls
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitTp
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsTail
import VerifiedLibraries.MuslRust.Proofs.V4.StaticInitTlsV4
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers

/-!
# MuslRust `static_init_tls` (`__init_tls`) Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTls`)

Verifies GCC-compiled `init_tlsAtom` (`static_init_tls(aux)` / weak alias `__init_tls(aux)`,
`stackNeed := 96 = 16 + 80`) via ProofLib V4 (`StaticInitTlsV4.init_tls_setup_reaches_v4` +
`init_tls_tail_reaches_v4`) on static `MuslRust` binaries with a `PT_TLS` program header
(`p_vaddr = tdataVaddr` 8-byte aligned, `p_filesz = 48`, `p_memsz = 80`, `p_align = 8`):
1. Runs the entire setup & phdr-scan segment (`+0x00 .. +0x188`, `98` insns across blocks `0..18`)
   on the V4 L2 IR `init_tls_setup_l2` with `tpidrOwn .full oldTp` framed outside.
2. Composes at `+0x188` with `init_tls_tail_reaches_v4` (`builtin_tls`, `__copy_tls`, `__init_tp`,
   and V4 epilogue `+0x198 .. +0x1a0`) to install `tpidrOwn .discarded tp`, `⌜tp.toNat % 8 = 0⌝`,
   `ErrnoOwn`, and `ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.V4
open StaticInitTlsInternal

private theorem bv_page_lo12_add' (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0xfff#64) = x := by
  have h := AtomSep.Pure.pageOf_add_lo12Of x
  simpa [Arm64.Obj.pageOf, Arm64.Obj.lo12Of] using h

private theorem readSlice4_eq_leBytes32_word32 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 4 ≤ bs.length) :
    AtomSep.Pure.readSlice bs off 4 = leBytes32 (word32OfBytesLE bs off) :=
  (AtomSep.Pure.leBytes32_word32OfBytesLE hbnd).symm

private theorem phdr_cur_next_addr (phdrAddr : BitVec 64) (idx : Nat) :
    (phdrAddr + BitVec.ofNat 64 (56 * idx)) + 56#64 = phdrAddr + BitVec.ofNat 64 (56 * (idx + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (56 * idx) + BitVec.ofNat 64 56 = BitVec.ofNat 64 (56 * (idx + 1))
  rw [ofNat64_add, Nat.mul_succ]

private theorem tls_cond_step_ne {tlsIdx idx : Nat} {a b : BitVec 64} (hne : idx ≠ tlsIdx) :
    (if tlsIdx < idx then a else b) = (if tlsIdx < idx + 1 then a else b) := by
  by_cases hlt : tlsIdx < idx
  · have hlt' : tlsIdx < idx + 1 := by omega
    simp only [hlt, hlt', ↓reduceIte]
  · have hlt' : ¬ (tlsIdx < idx + 1) := by omega
    simp only [hlt, hlt', ↓reduceIte]

private theorem step_load_u64_slice {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 64}
    (hPull : P ⊢ ptsTo base dq bs ∗ F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + 8 ≤ bs.length)
    (hVal : word64OfBytesLE bs off = v)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans hPull ?_
  refine ProofLib.Core.V5.wpOps_load_slice_u64_pulled_erased (A := arm64V4Arch) rfl hAddr hBnd ?_
  rwa [hVal]

private theorem step_load_u32_slice {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 32}
    (hPull : P ⊢ ptsTo base dq bs ∗ F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + 4 ≤ bs.length)
    (hVal : word32OfBytesLE bs off = v)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w32 addrVar :: rest) env k := by
  refine Entails.trans hPull ?_
  refine ProofLib.Core.V5.wpOps_load_slice_u32_pulled_erased (A := arm64V4Arch) rfl hAddr hBnd ?_
  rwa [hVal]

private theorem step_store_u32_slice {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 32}
    (hPull : P ⊢ ptsTo base .full bs ∗ F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = .int .w32 v)
    (hBnd : off + 4 ≤ bs.length)
    (hCont : (ptsTo base .full (AtomSep.Pure.writeSlice bs off (Arm64.leBytes32 v)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w32 addrVar valVar :: rest) env k := by
  refine Entails.trans hPull ?_
  refine ProofLib.Core.V5.wpOps_store_slice_erased (A := arm64V4Arch)
    hAddr (by rw [hVal]; rfl) (AtomSep.Pure.leBytes32_length v) hBnd rfl ?_
  unfold AtomSep.Pure.writeSlice at hCont
  rw [AtomSep.Pure.leBytes32_length] at hCont
  exact hCont

private theorem step_assert_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {condVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hCond : (envGet env condVar).asBool = true)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.assert condVar :: rest) env k := by
  have heq := ProofLib.V4.wpOp_assert_true_eq arm64V4Arch .erased envCtx cfg ab onExit condVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) hCond
  change P ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.assert condVar) env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  exact heq.symm ▸ hCont

private theorem step_condBr_split {envCtx : Arm64EnvCtx} {blkId tBlk eBlk : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cond : VarId} {tArgs eArgs : List VarId} {env : List Val} {P : SepProp}
    (hT : (envGet env cond).asBool = true → P ⊢ jump tBlk (envGetList env tArgs))
    (hF : (envGet env cond).asBool = false → P ⊢ jump eBlk (envGetList env eArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env := by
  rw [show wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env =
      if (envGet env cond).asBool then jump tBlk (envGetList env tArgs) else jump eBlk (envGetList env eArgs) from
    ProofLib.V4.wpTerm_condBr_erased_eq arm64V4Arch envCtx blkId jump post tailPost cond tBlk tArgs eBlk eArgs env]
  cases h : (envGet env cond).asBool with
  | true => simpa using hT h
  | false => simpa using hF h

private theorem step_br_erased {envCtx : Arm64EnvCtx} {blkId tgt : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {args : List VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ jump tgt (envGetList env args)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt args) env := by
  simpa only [wpTerm, arm64V4Arch_emitLeak_erased, emp_sepConj] using h

/-! ## V5 Program-Header Scan Loop (`Blocks 0..12`, `+0x00 .. +0xac`) -/

/-- V5 WP proof of the program-header scan loop at Block `5` (`+0x60`) of `init_tls_setup_l2`
    over flat `ptsTo` buffers (`aux`, `phdr`, `__default_stacksize`), by induction on
    `rem` (`idx + rem = phnum.toNat`), terminating into `static_init_tls_setup_at_blk13`. -/
private theorem phdr_scan_loop_v4
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (auxAddr phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (libcBs : List (BitVec 8))
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (haux_len : 48 ≤ auxBytes.length)
    (haux32 : word64OfBytesLE auxBytes 0x20 = 56#64)
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (hphdr6 : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx))
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0)
    (hlibc_len : libcBs.length = libcAtom.size) :
    let Rfix : SepProp :=
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs
    let post : List Val → SepProp := fun _ =>
      |==> (ptsTo auxAddr auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
            ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytes tdataVaddr) ∗
            ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs))
    ∀ (rem idx : Nat) (stackSzCur : List (BitVec 8)),
      idx + rem = phnum.toNat →
      stackSzCur.length = default_stacksizeAtom.size →
      (ptsTo auxAddr auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗ Rfix) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_l2 ab post (fun _ => ⌜False⌝) onExit 5
          [.int .w64 auxAddr,
           .int .w64 (phdrAddr + BitVec.ofNat 64 (56 * idx)),
           .int .w64 0#64,
           .int .w64 (BitVec.ofNat 64 rem),
           .int .w64 0#64,
           .int .w64 (if tlsIdx < idx then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64),
           .int .w64 (pl.symAddr "__default_stacksize"),
           .int .w64 phdrAddr,
           .int .w64 0x6474e551#64,
           .int .w64 0x800000#64] := by
  intro Rfix post rem
  induction rem with
  | zero =>
      intro idx stackSzCur hsum hstack_len
      have hidx_eq : idx = phnum.toNat := by omega
      have htls_seen : tlsIdx < idx := by omega
      -- Block 5 (`rem = 0`): branch taken to Block 13
      prog_enter
      repeat prog_pure
      dsimp only [wpOps]
      refine step_condBr_split (fun _ => ?_) (fun hZero => ?_)
      · simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          htls_seen, ↓reduceIte]
        have hTail := static_init_tls_setup_at_blk13 pl envCtx cfg ab onExit
          phdrAddr phnum tdataVaddr tlsIdx phdrDq phdrBytes libcBs
          (ptsTo auxAddr auxDq auxBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut))
          hMainTls hLibc hphdr_pos hphdr_len hphdr_bound htls_lt
          htls_vaddr htls_filesz htls_memsz htls_align htdata_align hlibc_len
        refine Entails.trans ?_
          (Entails.trans hTail
            (wpBlockTerm_mono arm64V4Arch .erased envCtx cfg init_tls_setup_l2 ab
              (fun _ => bupd_mono (by sep_perm)) (fun _ => Entails.refl _) (fun _ _ h => h)
              13 [.int .w64 0#64, .int .w64 (phdrAddr + BitVec.ofNat 64 (56 * tlsIdx))]))
        refine Entails.trans
          (Q := ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
            (ptsTo phdrAddr phdrDq phdrBytes ∗ Rfix ∗ ptsTo auxAddr auxDq auxBytes))
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (pack_stacksize_out pl stackSzCur hstack_len)) ?_
        dsimp only [Rfix]; sep_perm
      · simp [envGet] at hZero
  | succ rem' ih =>
      intro idx stackSzCur hsum hstack_len
      have hidx_lt : idx < phnum.toNat := by omega
      have hrem_ne : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 :=
        ofNat64_succ_ne_zero (by have := phnum.isLt; omega)
      have hLatch : ∀ (stackSzNext : List (BitVec 8)),
          stackSzNext.length = default_stacksizeAtom.size →
          (ptsTo auxAddr auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzNext ∗ Rfix) ⊢
            wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_l2 ab post (fun _ => ⌜False⌝) onExit 4
              [.int .w64 auxAddr,
               .int .w64 (phdrAddr + BitVec.ofNat 64 (56 * idx)),
               .int .w64 0#64,
               .int .w64 (BitVec.ofNat 64 (rem' + 1)),
               .int .w64 0#64,
               .int .w64 (if tlsIdx < idx + 1 then phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) else 0#64),
               .int .w64 (pl.symAddr "__default_stacksize"),
               .int .w64 phdrAddr,
               .int .w64 0x6474e551#64,
               .int .w64 0x800000#64] := by
        intro stackSzNext hstackNext_len
        -- Block 4 (`+0x54`): load `phent = 56`, `rem -= 1`, `curPhdr += 56`, branch to Block 5
        prog_enter
        repeat prog_pure
        refine step_load_u64_slice (base := auxAddr) (dq := auxDq) (bs := auxBytes)
          (off := 0x20) (v := 56#64) (by sep_perm)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64])
          (by omega) haux32 ?_
        repeat prog_pure
        dsimp only [wpOps]
        refine step_br_erased ?_
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ofNat64_succ_sub_one, phdr_cur_next_addr]
        exact Entails.trans (by sep_perm) (ih (idx + 1) stackSzNext (by omega) hstackNext_len)
      -- Block 5 (`rem = rem' + 1 ≠ 0`): fall through to Block 6
      prog_enter
      repeat prog_pure
      dsimp only [wpOps]
      refine step_condBr_split (fun hZero => ?_) (fun _ => ?_)
      · exact False.elim (hrem_ne (beq_iff_eq.mp (by simpa [envGet] using hZero)))
      -- Block 6 (`+0x64`): load `p_type`, compare with `6#32` (`PT_PHDR`)
      simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      prog_enter
      let ptype : BitVec 32 := word32OfBytesLE phdrBytes (56 * idx)
      refine step_load_u32_slice (base := phdrAddr) (dq := phdrDq) (bs := phdrBytes)
        (off := 56 * idx) (v := ptype) (by sep_perm) rfl (by omega) rfl ?_
      repeat prog_pure
      dsimp only [wpOps]
      refine step_condBr_split (fun hEq6 => ?_) (fun _ => ?_)
      · -- Block 1 (`+0x3c`, `PT_PHDR`): load `p_vaddr = phdrAddr`, `base := phdrAddr - phdrAddr = 0`
        have hEq6' : ptype = 6#32 := beq_iff_eq.mp (by simpa [envGet] using hEq6)
        have hne_tls : idx ≠ tlsIdx := by
          intro heq
          have h7 : ptype = 7#32 := (htls_iff idx hidx_lt).mpr heq
          rw [hEq6'] at h7; exact absurd h7 (by decide)
        have hpvaddr : word64OfBytesLE phdrBytes (56 * idx + 0x10) = phdrAddr :=
          hphdr6 idx hidx_lt hEq6'
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        prog_enter
        repeat prog_pure
        refine step_load_u64_slice (base := phdrAddr) (dq := phdrDq) (bs := phdrBytes)
          (off := 56 * idx + 0x10) (v := phdrAddr) (by sep_perm)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
            BitVec.add_assoc, ofNat64_add])
          (by omega) hpvaddr ?_
        repeat prog_pure
        dsimp only [wpOps]
        refine step_br_erased ?_
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          BitVec.sub_self, tls_cond_step_ne hne_tls]
        exact Entails.trans (by sep_perm) (hLatch stackSzCur hstack_len)
      · -- Block 7 (`+0x70`): `cmp w2, #2` (`PT_DYNAMIC`)
        simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        prog_enter
        repeat prog_pure
        dsimp only [wpOps]
        refine step_condBr_split (fun _ => ?_) (fun hNe2 => ?_)
        · -- Block 2 (`+0x48`): `cmp w2, #7` (`PT_TLS`)
          simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          prog_enter
          repeat prog_pure
          dsimp only [wpOps]
          refine step_condBr_split (fun hNe7 => ?_) (fun hNe7 => ?_)
          · -- Block 10 (`+0x88`): `cmp w2, w10` (`PT_GNU_STACK = 0x6474e551`)
            have hne7' : ptype ≠ 7#32 := by
              simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool] at hNe7
              exact bne_iff_ne.mp hNe7
            have hne_tls : idx ≠ tlsIdx := by
              intro heq; exact hne7' ((htls_iff idx hidx_lt).mpr heq)
            simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            prog_enter
            repeat prog_pure
            dsimp only [wpOps]
            refine step_condBr_split (fun _ => ?_) (fun _ => ?_)
            · -- Not `PT_GNU_STACK` → Block 4 directly
              simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                tls_cond_step_ne hne_tls]
              exact Entails.trans (by sep_perm) (hLatch stackSzCur hstack_len)
            · -- Block 11 (`+0x90`, `PT_GNU_STACK`): load `p_memsz` & current `__default_stacksize`
              simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              prog_enter
              repeat prog_pure
              let pmemsz : BitVec 64 := word64OfBytesLE phdrBytes (56 * idx + 0x28)
              let curSz : BitVec 32 := word32OfBytesLE stackSzCur 0
              have hszBnd : 4 ≤ stackSzCur.length := by rw [hstack_len]; decide
              refine step_load_u64_slice (base := phdrAddr) (dq := phdrDq) (bs := phdrBytes)
                (off := 56 * idx + 0x28) (v := pmemsz) (by sep_perm)
                (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64,
                  BitVec.add_assoc, ofNat64_add])
                (by omega) rfl ?_
              refine step_load_u32_slice (base := pl.symAddr "__default_stacksize") (dq := .full)
                (bs := stackSzCur) (off := 0) (v := curSz) (by sep_perm)
                (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.getD_some, Val.as64, BitVec.add_zero])
                (by omega) rfl ?_
              repeat prog_pure
              dsimp only [wpOps]
              refine step_condBr_split (fun _ => ?_) (fun _ => ?_)
              · -- `p_memsz ≤ curSz` → Block 4 with unchanged `stackSzCur`
                simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                  tls_cond_step_ne hne_tls]
                exact Entails.trans (by sep_perm) (hLatch stackSzCur hstack_len)
              · -- Block 12 (`+0xa0`): clamp `min(p_memsz, 0x800000)` and store into `__default_stacksize`
                simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                prog_enter
                repeat prog_pure
                let newVal : BitVec 32 :=
                  (if pmemsz.ule 0x800000#64 then pmemsz else 0x800000#64).truncate 32
                refine step_store_u32_slice (base := pl.symAddr "__default_stacksize")
                  (bs := stackSzCur) (off := 0) (v := newVal) (by sep_perm)
                  (by simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                    Option.getD_some, Val.as64, BitVec.add_zero])
                  rfl (by omega) ?_
                let stackSzNext := AtomSep.Pure.writeSlice stackSzCur 0 (Arm64.leBytes32 newVal)
                have hNextLen : stackSzNext.length = default_stacksizeAtom.size := by
                  dsimp only [stackSzNext]
                  rw [AtomSep.Pure.writeSlice_length
                    (by rw [AtomSep.Pure.leBytes32_length]; omega)]
                  exact hstack_len
                dsimp only [wpOps]
                refine step_br_erased ?_
                simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                  tls_cond_step_ne hne_tls]
                exact Entails.trans (by sep_perm) (hLatch stackSzNext hNextLen)
          · -- Block 3 (`+0x50`, `PT_TLS`): `idx = tlsIdx`, latch `tlsPhdr := curPhdr`
            have heq_tls : idx = tlsIdx := by
              simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool] at hNe7
              exact (htls_iff idx hidx_lt).mp (bne_eq_false_iff_eq.mp hNe7)
            simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            prog_enter
            repeat prog_pure
            dsimp only [wpOps]
            refine step_br_erased ?_
            have hLtSelf : tlsIdx < tlsIdx + 1 := Nat.lt_succ_self tlsIdx
            simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, heq_tls]
            rw [← heq_tls]
            have hLatch' := hLatch stackSzCur hstack_len
            simp only [heq_tls, hLtSelf, ↓reduceIte] at hLatch'
            rw [← heq_tls] at hLatch'
            exact Entails.trans (by sep_perm) hLatch'
        · -- Block 8 (`+0x78`, `PT_DYNAMIC`): `_DYNAMIC == 0#64` → Block 4
          have hne_tls : idx ≠ tlsIdx := by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asBool] at hNe2
            intro heq
            have h7 : ptype = 7#32 := (htls_iff idx hidx_lt).mpr heq
            rw [bne_eq_false_iff_eq.mp hNe2] at h7; exact absurd h7 (by decide)
          simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          prog_enter
          repeat prog_pure
          dsimp only [wpOps]
          refine step_condBr_split (fun _ => ?_) (fun hDynZ => ?_)
          · simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              tls_cond_step_ne hne_tls]
            exact Entails.trans (by sep_perm) (hLatch stackSzCur hstack_len)
          · simp [envGet] at hDynZ

/-- Full V5 WP proof for `init_tls_setup_l2` (Block `0` prologue → `phdr_scan_loop_v4` → Block `19`). -/
private theorem init_tls_setup_wp_v4
    (pl : LinkPlacement) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (auxAddr phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (hStackSz : envCtx.symAddr 2 = pl.symAddr "__default_stacksize")
    (hMainTls : envCtx.symAddr 3 = pl.atomAddr main_tlsAtomId)
    (hLibc : envCtx.symAddr 4 = pl.symAddr "__libc")
    (hDyn : envCtx.symAddr 6 = pl.symAddr "_DYNAMIC")
    (hDynZero : pl.symAddr "_DYNAMIC" = 0#64)
    (haux_len : 48 ≤ auxBytes.length)
    (haux24 : word64OfBytesLE auxBytes 0x18 = phdrAddr)
    (haux32 : word64OfBytesLE auxBytes 0x20 = 56#64)
    (haux40 : word64OfBytesLE auxBytes 0x28 = phnum)
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (hphdr6 : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx))
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size) :
    let post : List Val → SepProp := fun _ =>
      |==> (ptsTo auxAddr auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
            ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytes tdataVaddr) ∗
            ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs))
    (ptsTo auxAddr auxDq auxBytes ∗
      ptsTo phdrAddr phdrDq phdrBytes ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full libcBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg init_tls_setup_l2 ab post (fun _ => ⌜False⌝) onExit 0
        [.int .w64 auxAddr] := by
  intro post
  -- Block 0 (`+0x00`): load `phdrAddr` (`aux + 0x18`), `_DYNAMIC = 0`, `&__default_stacksize`,
  -- `PT_GNU_STACK = 0x6474e551`, `0x800000`, `phnum` (`aux + 0x28`), branch to Block 5.
  prog_enter
  repeat prog_pure
  refine step_load_u64_slice (base := auxAddr) (dq := auxDq) (bs := auxBytes)
    (off := 0x18) (v := phdrAddr) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64])
    (by omega) haux24 ?_
  repeat prog_pure
  refine step_assert_erased (by simp [envGet]) ?_
  repeat prog_pure
  refine step_load_u64_slice (base := auxAddr) (dq := auxDq) (bs := auxBytes)
    (off := 0x28) (v := phnum) (by sep_perm)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64])
    (by omega) haux40 ?_
  dsimp only [wpOps]
  refine step_br_erased ?_
  have hA2 : arm64V4Arch.symAddr envCtx 2 = pl.symAddr "__default_stacksize" := hStackSz
  have hA6 : arm64V4Arch.symAddr envCtx 6 = 0#64 := hDyn.trans hDynZero
  have hPhnumEq : BitVec.ofNat 64 phnum.toNat = phnum := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hPhdr0 : phdrAddr + BitVec.ofNat 64 (56 * 0) = phdrAddr := by simp
  have hNotLt0 : ¬ (tlsIdx < 0) := Nat.not_lt_zero tlsIdx
  simp only [envGetList, List.map_cons, List.map_nil, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hA2, hA6]
  have hLoop := phdr_scan_loop_v4 pl envCtx cfg ab onExit
    auxAddr phdrAddr phnum tdataVaddr tlsIdx auxDq auxBytes phdrDq phdrBytes libcBs
    hMainTls hLibc haux_len haux32 hphdr_pos hphdr_len hphdr_bound
    htls_lt hphdr6 htls_iff htls_vaddr htls_filesz htls_memsz htls_align htdata_align hlibc_len
    phnum.toNat 0 stackSzBs (Nat.zero_add phnum.toNat) hstack_len
  simp only [hPhnumEq, hPhdr0, hNotLt0, ↓reduceIte] at hLoop
  exact Entails.trans (by sep_perm) hLoop

/-! ## Public `static_init_tls` (`__init_tls`) Theorems -/

/-- General `init_tlsAtom` (`static_init_tls` / `__init_tls`) contract parameterized over persistent
    context `ctx` and callee `AbiCallOk` hypotheses. -/
theorem static_init_tls_rust_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false))
        ctx (copyTlsRustSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false))
        ctx (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id) ctx
      (staticInitTlsRustSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [staticInitTlsRustSpec]
  apply Reaches.assert_pure
    (φ := 48 ≤ auxBytes.length ∧
      rb0.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
      word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
      word64OfBytesLE auxBytes 0x20 = 56#64 ∧
      word64OfBytesLE auxBytes 0x28 = phnum ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum.toNat ∧
      phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
      tlsIdx < phnum.toNat ∧
      (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧
      tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧
      tdataBytes.length = 48 ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size)
    (by sep_cancel)
  rintro ⟨haux_len, _, haux24, haux32, haux40, hphdr_pos, hphdr_len, hphdr_bound, htls_lt,
    hphdr6, htls_iff, htls_vaddr, htls_filesz, htls_memsz, htls_align,
    htdata_align, htdata_bound, htdata_len, hdyn_zero, hmain_ne, hbuiltin_bound,
    hstack_len, hlibc_len, hsys_len⟩
  -- Unpack `BssDataAtomInit main_tlsAtom pl` and `BssDataAtomInit builtin_tlsAtom pl`
  have hMainBss : BssDataAtomInit main_tlsAtom pl ⊢
      ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) := by
    dsimp only [BssDataAtomInit, main_tlsAtom]
    exact Entails.refl _
  have hBuiltinBss : BssDataAtomInit builtin_tlsAtom pl ⊢
      ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) := by
    dsimp only [BssDataAtomInit, builtin_tlsAtom, Pure.builtinTlsBytes]
    exact Entails.refl _
  -- Build the V4 environment context for `init_tls_setup_l2`
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty fun sym =>
    match sym with
    | 2 => pl.symAddr "__default_stacksize"
    | 3 => pl.atomAddr main_tlsAtomId
    | 4 => pl.symAddr "__libc"
    | 6 => pl.symAddr "_DYNAMIC"
    | 7 => Arm64.Obj.pageOf (pl.gotSlot (.sym "_DYNAMIC" true))
    | _ => 0#64
  let setupPre : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.atomAddr main_tlsAtomId) .full (List.replicate 48 0#8) ∗
    ptsTo (pl.symAddr "__libc") .full libcBs
  let setupPost : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytes tdataVaddr) ∗
    ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs)
  let Rframe : SepProp :=
    ctx ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
    tpidrOwn .full oldTp
  -- Extract `16 ≤ rb0.sp.toNat` from `StackBelow rb0.sp 96` (non-destructively)
  have hStackCheck : StackBelow rb0.sp 96 ⊢ ⌜16 ≤ rb0.sp.toNat⌝ ∗ StackBelow rb0.sp 96 := by
    refine Entails.trans (stackBelow_alloc (sp := rb0.sp) (cap := 96) (frame := 16) (by decide)) ?_
    refine pure_sepConj_elim_left fun h16 => pure_sepConj_intro_left h16 ?_
    exact Entails.of_eq (by simpa using stackBelow_free_uninit (sp := rb0.sp) (rem := 80) h16)
  -- Stage 1: V4 lowering of `+0x00 .. +0x188` (98 insns across blocks `0..18`) with `Rframe` framed outside
  have hSetup : Reaches onExit (pl.atomAddr init_tlsAtom.id)
      ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗ setupPre) ∗ Rframe)
      (fun pc' =>
        (⌜pc' = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗
          ∃ₛ rb1 : MachineRegs,
            ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
            regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            setupPost) ∗ Rframe) :=
    Reaches.frame (R := Rframe)
      (init_tls_setup_reaches_v4 (onExit := onExit) pl ctx envCtx rb0 96 setupPre setupPost
        hcode hgot rfl rfl rfl rfl rfl hsp0 (by decide)
        (fun tp ab => by
          dsimp only [setupPre, setupPost, wpFnTerm, init_tls_setup_l2, init_tls_l2]
          exact init_tls_setup_wp_v4 pl envCtx { tlsBase := tp } ab (fun out _ => onExit out)
            rb0.x0 phdrAddr phnum tdataVaddr tlsIdx auxDq auxBytes phdrDq phdrBytes stackSzBs libcBs
            rfl rfl rfl rfl hdyn_zero haux_len haux24 haux32 haux40
            hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
            htls_vaddr htls_filesz htls_memsz htls_align htdata_align hstack_len hlibc_len))
  refine Reaches.mono_pre
    (P' := ⌜16 ≤ rb0.sp.toNat⌝ ∗ ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 96 ∗ setupPre) ∗ Rframe))
    (by
      have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      refine Entails.trans
        (Q := (ctx ∗ ctx) ∗ StackBelow rb0.sp 96 ∗
          BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
          (regsOwn rb0 ∗ ptsTo rb0.x0 auxDq auxBytes ∗ ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
            ptsTo (pl.symAddr "__libc") .full libcBs ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp))
        (Entails.trans (by sep_perm) (sepConj_mono_left _ hDup)) ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono hStackCheck (sepConj_mono hMainBss (sepConj_mono_left _ hBuiltinBss)))) ?_
      dsimp only [setupPre, Rframe]
      sep_perm)
    (Reaches.pure_left fun hSp16 => ?_)
  refine Reaches.bind hSetup fun pc1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗
      ∃ₛ rb1 : MachineRegs,
        ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          setupPost ∗
          ptsTo tdataVaddr tdataDq tdataBytes ∗
          ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
          ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
          tpidrOwn .full oldTp))
    (by
      refine Entails.trans
        (Q := ⌜pc1 = pl.atomAddr init_tlsAtom.id + 0x188#64⌝ ∗
          ((∃ₛ rb1 : MachineRegs,
            ⌜CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb1.x29 } rb1⌝ ∗
            regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            setupPost) ∗ Rframe))
        (by sep_perm) ?_
      refine sepConj_mono_right _ ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb1 => Entails.trans ?_ (sepExists_intro _ rb1)
      dsimp only [Rframe]; sep_perm)
    (Reaches.pure_left fun hPc1 => ?_)
  subst hPc1
  refine Reaches.exists_left fun rb1 => Reaches.pure_left fun hCs1 => ?_
  -- Stage 2: Tail (`+0x188 .. +0x1a0`) via `init_tls_tail_reaches_v4`
  let libcSetup := staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs
  let copySpec := copyTlsRustSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
    .full tdataDq .full tdataBytes libcSetup
  let initTpSpec' := initTpSpec pl oldTp (copyTlsRustTdBs (pl.atomAddr builtin_tlsAtom.id))
    libcSetup sysinfoDq sysinfoBs
  let mem := pl.atomAddr builtin_tlsAtom.id
  let td := Pure.copyTlsTd8 mem
  let tp := Pure.copyTlsTp8 mem
  let Rcopy : SepProp :=
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  let Rinit : MachineRegs → SepProp := fun rb2 =>
    ⌜rb2.x0 = td ∧ tp = td + 0xc8#64 ∧ tp.toNat % 8 = 0⌝ ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)
  let Rpost : SepProp :=
    ⌜tp.toNat % 8 = 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    ptsTo rb0.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__libc") .full (staticInitTlsLibcOut (pl.atomAddr main_tlsAtom.id) libcBs) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs
  have hLibcSlices := staticInitTlsLibcSetup_slices (pl.atomAddr main_tlsAtom.id) hlibc_len
  have hLibcSetupLen := staticInitTlsLibcSetup_length (pl.atomAddr main_tlsAtom.id) hlibc_len
  have hTail := init_tls_tail_reaches_v4 (onExit := onExit) pl ctx rb0 rb1 96
    copySpec initTpSpec' Rcopy Rinit Rpost
    hcode hsp0 hSp16 (by decide) (by dsimp [copySpec, copyTlsRustSpec]; decide)
    (by dsimp [initTpSpec', initTpSpec]; decide) hCs1
    (hcopy libcSetup)
    (hinit_tp (copyTlsRustTdBs (pl.atomAddr builtin_tlsAtom.id)) libcSetup)
    (fun rb2 => by
      dsimp only [copySpec, copyTlsRustSpec, initTpSpec', initTpSpec, Rcopy, Rinit]
      refine Entails.trans
        (Q := ⌜rb2.x0 = td ∧ td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
            tp = td + 0xc8#64 ∧ tp.toNat % 8 = 0⌝ ∗
          (ptsTo td .full (copyTlsRustTdBs mem) ∗
           ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
           ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytes tdataVaddr) ∗
           ptsTo tdataVaddr tdataDq tdataBytes ∗
           ptsTo (pl.symAddr "__libc") .full libcSetup ∗
           ptsTo rb0.x0 auxDq auxBytes ∗
           ptsTo phdrAddr phdrDq phdrBytes ∗
           (∃ₛ stackSzOut,
             ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
             ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
           ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
           tpidrOwn .full oldTp))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hrb2, htd_bnd, htp_eq, htp_al⟩ => ?_
      refine Entails.trans
        (Q := ((ptsTo td .full (copyTlsRustTdBs mem) ∗
            ptsTo (pl.symAddr "__libc") .full libcSetup ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            tpidrOwn .full oldTp) ∗
          (ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut))) ∗
          ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytes tdataVaddr))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine sepConj_mono ?_ ?_
      · refine pure_sepConj_intro_left
          ⟨by rw [hrb2]; exact htd_bnd, copyTlsRustTdBs_length mem, hLibcSetupLen, hsys_len⟩ ?_
        rw [hrb2]; exact Entails.refl _
      · exact pure_sepConj_intro_left ⟨hrb2, htp_eq, htp_al⟩ (Entails.refl _))
    (fun rb2 rb3 => by
      dsimp only [initTpSpec', initTpSpec, Rinit, Rpost]
      refine Entails.trans
        (Q := ⌜rb3.x0 = 0#64⌝ ∗ ⌜rb2.x0 = td ∧ tp = td + 0xc8#64 ∧ tp.toNat % 8 = 0⌝ ∗
          (tpidrOwn .discarded (rb2.x0 + 0xc8#64) ∗
            ErrnoOwn ∗
            ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcSetup 0 [1#8]) ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo tdataVaddr tdataDq tdataBytes ∗
            (∃ₛ stackSzOut,
              ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
              ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hx0 =>
        pure_sepConj_elim_left fun ⟨hrb2, htp_eq, htp_al⟩ => ?_
      rw [hrb2, ← htp_eq]
      refine pure_sepConj_intro_left hx0 (pure_sepConj_intro_left htp_al ?_)
      rw [staticInitTlsLibcOut_def]
      sep_perm)
  refine Reaches.mono_pre ?_ hTail
  dsimp only [setupPost, copySpec, copyTlsRustSpec, Rcopy]
  refine Entails.trans
    (Q := (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 16#64) (96 - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        (ptsTo (pl.atomAddr builtin_tlsAtomId) .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
          ptsTo (pl.atomAddr main_tlsAtom.id) .full (mainTlsModuleBytes tdataVaddr) ∗
          ptsTo tdataVaddr tdataDq tdataBytes ∗
          ptsTo (pl.symAddr "__libc") .full libcSetup) ∗
        (ptsTo rb0.x0 auxDq auxBytes ∗
          ptsTo phdrAddr phdrDq phdrBytes ∗
          (∃ₛ stackSzOut,
            ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
          ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
          tpidrOwn .full oldTp)))
    (by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ ?_))))
  exact pure_sepConj_intro_left
    ⟨hbuiltin_bound, hmain_ne, htdata_bound, htdata_len, hLibcSetupLen,
      hLibcSlices.1, hLibcSlices.2.1, hLibcSlices.2.2⟩
    (Entails.refl _)

@[fn_spec "__init_tls"]
theorem init_tls_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x190 = none)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none)
    (hcode_init : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcode_copy : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hcode_tp : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hcode_set : ctx ⊢ CodeAtomLoaded set_thread_areaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_tls") ctx
      (staticInitTlsRustSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  apply static_init_tls_rust_ok_of_ctx onExit pl ctx
    oldTp phdrAddr phnum tdataVaddr tlsIdx
    auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hcode_init hgot
  · intro libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_copy]
    exact copy_tls_sym_ok (pl.atomAddr main_tlsAtom.id) tdataVaddr
      .full tdataDq .full tdataBytes libcBs'
      hsym_copy hven_memcpy hcode_copy hmemcpy
  · intro tdBs libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_init_tp]
    exact AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode_tp hcode_set))
      (init_tp_sym_ok oldTp tdBs libcBs' sysinfoDq sysinfoBs hsym_init_tp hsym_set_tp hven_set_tp)

end VerifiedLibraries.MuslRust
end
