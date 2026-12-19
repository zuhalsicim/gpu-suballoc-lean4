import GpuSuballocVerify.Alignment
import GpuSuballocVerify.Granularity

namespace GpuSuballocVerify

/-- Half-open VRAM byte interval `[offset, offset + size)`. -/
structure Block where
  offset : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- Exclusive end offset of a memory block. -/
def Block.endAddr (b : Block) : Nat :=
  b.offset + b.size

/-- Two blocks are disjoint iff one finishes at or before the other starts. -/
def Block.disjoint (a b : Block) : Prop :=
  a.endAddr ≤ b.offset ∨ b.endAddr ≤ a.offset

theorem Block.disjoint_symm {a b : Block} (h : Block.disjoint a b) : Block.disjoint b a := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem Block.disjoint_no_shared_byte {a b : Block} {addr : Nat} (h : Block.disjoint a b)
    (ha_lo : a.offset ≤ addr) (ha_hi : addr < a.endAddr)
    (hb_lo : b.offset ≤ addr) (hb_hi : addr < b.endAddr) : False := by
  unfold Block.disjoint Block.endAddr at *
  omega

/-- Sum of sizes of all blocks in a list. -/
def totalBytes : List Block → Nat
  | [] => 0
  | b :: bs => b.size + totalBytes bs

theorem totalBytes_append (xs ys : List Block) :
    totalBytes (xs ++ ys) = totalBytes xs + totalBytes ys := by
  induction xs with
  | nil => simp [totalBytes]
  | cons x xs ih =>
    simp [totalBytes, ih, Nat.add_assoc]

/-- `SortedDisjointFrom lb bs` means every block in `bs` has positive size, starts at or after
`lb`, and finishes at or before the next block starts. -/
def SortedDisjointFrom (lb : Nat) : List Block → Prop
  | [] => True
  | b :: bs => lb ≤ b.offset ∧ 0 < b.size ∧ SortedDisjointFrom b.endAddr bs

/-- Every block in `bs` lies inside `[0, heapSize)`. -/
def AllInBounds (heapSize : Nat) (bs : List Block) : Prop :=
  ∀ b ∈ bs, b.endAddr ≤ heapSize

/-- Every block in `xs` is disjoint from every block in `ys`. -/
def DisjointLists (xs ys : List Block) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, Block.disjoint x y

/-- No two adjacent blocks touch: every adjacent pair has a strict positive gap between them
(canonical fully-coalesced free list). -/
def StrictlySeparated : List Block → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.endAddr < b.offset ∧ StrictlySeparated (b :: rest)

theorem SortedDisjointFrom_weaken {lb1 lb2 : Nat} {bs : List Block}
    (hle : lb1 ≤ lb2) (h : SortedDisjointFrom lb2 bs) : SortedDisjointFrom lb1 bs := by
  cases bs with
  | nil => trivial
  | cons b bs =>
    rcases h with ⟨hlo, hpos, hrest⟩
    exact ⟨Nat.le_trans hle hlo, hpos, hrest⟩

theorem SortedDisjointFrom_mem_ge {lb : Nat} {bs : List Block}
    (h : SortedDisjointFrom lb bs) : ∀ b ∈ bs, lb ≤ b.offset ∧ 0 < b.size := by
  induction bs generalizing lb with
  | nil =>
    intro b hb
    cases hb
  | cons x xs ih =>
    rcases h with ⟨hlo, hpos, hrest⟩
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hmem
    · exact ⟨hlo, hpos⟩
    · have hsub := ih hrest b hmem
      unfold Block.endAddr at hsub
      exact ⟨by omega, hsub.2⟩

theorem SortedDisjointFrom_index_lt {lb : Nat} {bs : List Block}
    (h : SortedDisjointFrom lb bs) :
    ∀ {i j : Nat} (hi : i < bs.length) (hj : j < bs.length),
      i < j → bs[i].endAddr ≤ bs[j].offset := by
  induction bs generalizing lb with
  | nil =>
    intro i j hi
    cases hi
  | cons x xs ih =>
    rcases h with ⟨_, _, hrest⟩
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        have hmem : xs[j'] ∈ xs := List.getElem_mem hj'
        exact (SortedDisjointFrom_mem_ge hrest _ hmem).1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih hrest (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hij)

theorem SortedDisjointFrom_pairwise_disjoint {lb : Nat} {bs : List Block}
    (h : SortedDisjointFrom lb bs) {i j : Nat} (hi : i < bs.length) (hj : j < bs.length)
    (hne : i ≠ j) : Block.disjoint bs[i] bs[j] := by
  match Nat.lt_or_ge i j with
  | Or.inl hlt => exact Or.inl (SortedDisjointFrom_index_lt h hi hj hlt)
  | Or.inr hge =>
    have hgt : j < i := by omega
    exact Or.inr (SortedDisjointFrom_index_lt h hj hi hgt)

/-- Insert a block `b` into a sorted block list in ascending offset order. -/
def insertSorted (b : Block) : List Block → List Block
  | [] => [b]
  | x :: xs => if b.offset ≤ x.offset then b :: x :: xs else x :: insertSorted b xs

theorem insertSorted_totalBytes (b : Block) (bs : List Block) :
    totalBytes (insertSorted b bs) = b.size + totalBytes bs := by
  induction bs with
  | nil => simp [insertSorted, totalBytes]
  | cons x xs ih =>
    unfold insertSorted
    split
    · simp [totalBytes]
    · simp [totalBytes, ih]
      omega

theorem insertSorted_mem (b x : Block) (bs : List Block) :
    x ∈ insertSorted b bs ↔ x = b ∨ x ∈ bs := by
  induction bs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · intro h
        rcases h with rfl | h | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · intro h
        rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem insertSorted_sorted {lb : Nat} {b : Block} {bs : List Block}
    (hlo : lb ≤ b.offset) (hpos : 0 < b.size)
    (hdisj : ∀ x ∈ bs, Block.disjoint b x)
    (hsorted : SortedDisjointFrom lb bs) :
    SortedDisjointFrom lb (insertSorted b bs) := by
  induction bs generalizing lb with
  | nil =>
    exact ⟨hlo, hpos, trivial⟩
  | cons x xs ih =>
    rcases hsorted with ⟨hxlo, hxpos, hrest⟩
    have hbx : Block.disjoint b x := hdisj x (by simp)
    have hxs : ∀ y ∈ xs, Block.disjoint b y := fun y hy => hdisj y (by simp [hy])
    unfold insertSorted
    split
    · rename_i hle
      have hbend : b.endAddr ≤ x.offset := by
        unfold Block.disjoint at hbx
        unfold Block.endAddr at hbx ⊢
        omega
      exact ⟨hlo, hpos, ⟨hbend, hxpos, hrest⟩⟩
    · rename_i hgt
      have hxend : x.endAddr ≤ b.offset := by
        unfold Block.disjoint at hbx
        unfold Block.endAddr at hbx ⊢
        omega
      exact ⟨hxlo, hxpos, ih hxend hxs hrest⟩

/-- Merge any adjacent touching blocks in a sorted free list until strictly separated. -/
def coalesce : List Block → List Block
  | [] => []
  | [b] => [b]
  | a :: b :: rest =>
      if a.endAddr = b.offset then
        coalesce ({ offset := a.offset, size := a.size + b.size } :: rest)
      else
        a :: coalesce (b :: rest)
termination_by bs => bs.length

theorem coalesce_totalBytes (bs : List Block) :
    totalBytes (coalesce bs) = totalBytes bs := by
  match bs with
  | [] => simp [coalesce, totalBytes]
  | [b] => simp [coalesce, totalBytes]
  | a :: b :: rest =>
    unfold coalesce
    split
    · rw [coalesce_totalBytes]
      simp [totalBytes, Nat.add_assoc]
    · simp only [totalBytes]
      rw [coalesce_totalBytes]
      simp [totalBytes]
termination_by bs.length

theorem coalesce_sorted {lb : Nat} (bs : List Block) (h : SortedDisjointFrom lb bs) :
    SortedDisjointFrom lb (coalesce bs) := by
  match bs with
  | [] => simp [coalesce, SortedDisjointFrom]
  | [b] => simpa [coalesce] using h
  | a :: b :: rest =>
    rcases h with ⟨halo, hapos, hblo, hbpos, hrest⟩
    unfold coalesce
    split
    · rename_i htouch
      have hmerged : SortedDisjointFrom lb ({ offset := a.offset, size := a.size + b.size } :: rest) := by
        refine ⟨halo, by simp only; omega, ?_⟩
        have hend : ({ offset := a.offset, size := a.size + b.size } : Block).endAddr = b.endAddr := by
          simp only [Block.endAddr] at htouch ⊢
          omega
        rw [hend]
        exact hrest
      exact coalesce_sorted _ hmerged
    · exact ⟨halo, hapos, coalesce_sorted (b :: rest) ⟨hblo, hbpos, hrest⟩⟩
termination_by bs.length

theorem coalesce_inBounds {heapSize : Nat} (bs : List Block) (h : AllInBounds heapSize bs) :
    AllInBounds heapSize (coalesce bs) := by
  match bs with
  | [] => simp [coalesce, AllInBounds]
  | [b] => simpa [coalesce] using h
  | a :: b :: rest =>
    have ha : a.endAddr ≤ heapSize := h a (by simp)
    have hb : b.endAddr ≤ heapSize := h b (by simp)
    unfold coalesce
    split
    · rename_i htouch
      apply coalesce_inBounds
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · simp only [Block.endAddr] at htouch hb ⊢
        omega
      · exact h x (by simp [hmem])
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ha
      · exact coalesce_inBounds (b :: rest) (fun y hy => h y (by simp [hy])) x hmem
termination_by bs.length

theorem coalesce_disjoint_block {x : Block} (hxpos : 0 < x.size) (bs : List Block)
    (h : ∀ y ∈ bs, Block.disjoint x y) :
    ∀ y ∈ coalesce bs, Block.disjoint x y := by
  match bs with
  | [] =>
    intro y hy
    simp [coalesce] at hy
  | [b] =>
    simpa [coalesce] using h
  | a :: b :: rest =>
    have hxa : Block.disjoint x a := h a (by simp)
    have hxb : Block.disjoint x b := h b (by simp)
    unfold coalesce
    split
    · rename_i htouch
      apply coalesce_disjoint_block hxpos
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hmem
      · simp only [Block.disjoint, Block.endAddr] at hxa hxb htouch ⊢
        omega
      · exact h y (by simp [hmem])
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hmem
      · exact hxa
      · exact coalesce_disjoint_block hxpos (b :: rest) (fun z hz => h z (by simp [hz])) y hmem
termination_by bs.length

theorem coalesce_head_offset_ge {lb : Nat} (bs : List Block)
    (h : SortedDisjointFrom lb bs) :
    match coalesce bs with
    | [] => True
    | c :: _ => lb ≤ c.offset := by
  have hs := coalesce_sorted bs h
  cases hcs : coalesce bs with
  | nil => trivial
  | cons c cs =>
    rw [hcs] at hs
    exact hs.1

theorem coalesce_strictlySeparated {lb : Nat} (bs : List Block) (h : SortedDisjointFrom lb bs) :
    StrictlySeparated (coalesce bs) := by
  match bs with
  | [] => simp [coalesce, StrictlySeparated]
  | [b] => simp [coalesce, StrictlySeparated]
  | a :: b :: rest =>
    rcases h with ⟨halo, hapos, hblo, hbpos, hrest⟩
    unfold coalesce
    split
    · rename_i htouch
      have hmerged : SortedDisjointFrom lb ({ offset := a.offset, size := a.size + b.size } :: rest) := by
        refine ⟨halo, by simp only; omega, ?_⟩
        have hend : ({ offset := a.offset, size := a.size + b.size } : Block).endAddr = b.endAddr := by
          simp only [Block.endAddr] at htouch ⊢
          omega
        rw [hend]
        exact hrest
      exact coalesce_strictlySeparated _ hmerged
    · rename_i hne
      have hlt : a.endAddr < b.offset := by omega
      have htailSep := coalesce_strictlySeparated (b :: rest) ⟨hblo, hbpos, hrest⟩
      have htailSorted := coalesce_sorted (b :: rest) ⟨Nat.le_refl b.offset, hbpos, hrest⟩
      cases hcs : coalesce (b :: rest) with
      | nil => simp [StrictlySeparated]
      | cons c cs =>
        rw [hcs] at htailSep htailSorted
        exact ⟨Nat.lt_of_lt_of_le hlt htailSorted.1, htailSep⟩
termination_by bs.length

/-- First-fit aligned free-block split producing optional prefix and suffix free fragments. -/
def splitFreeList (reqSize align : Nat) : List Block → Option (Block × List Block)
  | [] => none
  | f :: rest =>
      let alignedOffset := alignUp f.offset align
      if alignedOffset + reqSize ≤ f.endAddr then
        let prefixFrag : List Block :=
          if f.offset < alignedOffset then
            [{ offset := f.offset, size := alignedOffset - f.offset }]
          else
            []
        let allocBlk : Block := { offset := alignedOffset, size := reqSize }
        let suffixFrag : List Block :=
          if alignedOffset + reqSize < f.endAddr then
            [{ offset := alignedOffset + reqSize, size := f.endAddr - (alignedOffset + reqSize) }]
          else
            []
        some (allocBlk, prefixFrag ++ suffixFrag ++ rest)
      else
        match splitFreeList reqSize align rest with
        | none => none
        | some (allocBlk, rest') => some (allocBlk, f :: rest')

/-- Remove the live allocation starting at `offset`, returning it and the remaining live list. -/
def removeLive (offset : Nat) : List Block → Option (Block × List Block)
  | [] => none
  | b :: rest =>
      if b.offset = offset then
        some (b, rest)
      else
        match removeLive offset rest with
        | none => none
        | some (removed, rest') => some (removed, b :: rest')

/-- GPU memory sub-allocator heap tracking sorted disjoint live and free intervals. -/
structure Heap where
  heapSize : Nat
  live : List Block
  free : List Block
  deriving DecidableEq, Repr

/-- Core heap safety invariant: sorted disjoint live/free lists, bounds containment,
mutual live/free non-overlap, and exact VRAM byte conservation. -/
structure ValidHeap (h : Heap) : Prop where
  live_sorted : SortedDisjointFrom 0 h.live
  free_sorted : SortedDisjointFrom 0 h.free
  live_inBounds : AllInBounds h.heapSize h.live
  free_inBounds : AllInBounds h.heapSize h.free
  live_free_disjoint : DisjointLists h.live h.free
  byte_conservation : totalBytes h.live + totalBytes h.free = h.heapSize

/-- Initialize an empty GPU heap of `heapSize` bytes. -/
def Heap.init (heapSize : Nat) : Heap :=
  if heapSize = 0 then
    { heapSize := 0, live := [], free := [] }
  else
    { heapSize := heapSize, live := [], free := [{ offset := 0, size := heapSize }] }

/-- Allocate `reqSize` bytes aligned to `align` via first-fit block splitting. -/
def Heap.alloc (h : Heap) (reqSize align : Nat) : Option (Block × Heap) :=
  if reqSize = 0 ∨ align = 0 then
    none
  else
    match splitFreeList reqSize align h.free with
    | none => none
    | some (blk, free') =>
        some (blk, { heapSize := h.heapSize, live := insertSorted blk h.live, free := free' })

/-- Free the live allocation at `offset` and coalesce adjacent free blocks. -/
def Heap.freeBlock (h : Heap) (offset : Nat) : Option Heap :=
  match removeLive offset h.live with
  | none => none
  | some (blk, live') =>
      some { heapSize := h.heapSize, live := live', free := coalesce (insertSorted blk h.free) }

theorem Heap.init_valid (heapSize : Nat) : ValidHeap (Heap.init heapSize) := by
  unfold Heap.init
  split
  · rename_i h0
    subst h0
    refine ⟨trivial, trivial, ?_, ?_, ?_, by simp [totalBytes]⟩
    · intro b hb; cases hb
    · intro b hb; cases hb
    · intro x hx; cases hx
  · rename_i hne
    have hpos : 0 < heapSize := by omega
    refine ⟨trivial, ⟨Nat.le_refl 0, hpos, trivial⟩, ?_, ?_, ?_, by simp [totalBytes]⟩
    · intro b hb; cases hb
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      simp [Block.endAddr]
    · intro x hx; cases hx

theorem Heap.init_strictlySeparated (heapSize : Nat) :
    StrictlySeparated (Heap.init heapSize).free := by
  unfold Heap.init
  split <;> simp [StrictlySeparated]

theorem ValidHeap.live_pairwise_disjoint {h : Heap} (hv : ValidHeap h)
    {i j : Nat} (hi : i < h.live.length) (hj : j < h.live.length) (hne : i ≠ j) :
    Block.disjoint h.live[i] h.live[j] :=
  SortedDisjointFrom_pairwise_disjoint hv.live_sorted hi hj hne

theorem ValidHeap.free_pairwise_disjoint {h : Heap} (hv : ValidHeap h)
    {i j : Nat} (hi : i < h.free.length) (hj : j < h.free.length) (hne : i ≠ j) :
    Block.disjoint h.free[i] h.free[j] :=
  SortedDisjointFrom_pairwise_disjoint hv.free_sorted hi hj hne

theorem ValidHeap.live_free_nonoverlap {h : Heap} (hv : ValidHeap h)
    {a b : Block} (ha : a ∈ h.live) (hb : b ∈ h.free) :
    Block.disjoint a b :=
  hv.live_free_disjoint a ha b hb

/-- Local specification of splitting a single free block `f` into prefix + live + suffix. -/
private theorem split_single_properties {lb heapSize reqSize align : Nat} {f : Block} {rest : List Block}
    (hreq : 0 < reqSize) (ha : 0 < align)
    (hfit : alignUp f.offset align + reqSize ≤ f.endAddr)
    (hsorted : SortedDisjointFrom lb (f :: rest))
    (hinB : AllInBounds heapSize (f :: rest)) :
    let alignedOffset := alignUp f.offset align
    let prefixFrag : List Block :=
      if f.offset < alignedOffset then [{ offset := f.offset, size := alignedOffset - f.offset }] else []
    let allocBlk : Block := { offset := alignedOffset, size := reqSize }
    let suffixFrag : List Block :=
      if alignedOffset + reqSize < f.endAddr then
        [{ offset := alignedOffset + reqSize, size := f.endAddr - (alignedOffset + reqSize) }]
      else []
    allocBlk.offset % align = 0 ∧
    allocBlk.size = reqSize ∧
    lb ≤ allocBlk.offset ∧
    allocBlk.endAddr ≤ heapSize ∧
    SortedDisjointFrom lb (prefixFrag ++ suffixFrag ++ rest) ∧
    AllInBounds heapSize (prefixFrag ++ suffixFrag ++ rest) ∧
    (∀ y ∈ prefixFrag ++ suffixFrag ++ rest, Block.disjoint allocBlk y) ∧
    (∀ x : Block, Block.disjoint x f →
      Block.disjoint x allocBlk ∧ ∀ y ∈ prefixFrag ++ suffixFrag, Block.disjoint x y) ∧
    allocBlk.size + totalBytes (prefixFrag ++ suffixFrag ++ rest) = totalBytes (f :: rest) := by
  rcases hsorted with ⟨hflo, hfpos, hrestSorted⟩
  have hfEnd : f.endAddr ≤ heapSize := hinB f (by simp)
  have hge : f.offset ≤ alignUp f.offset align := alignUp_ge f.offset align ha
  dsimp only
  let alignedOffset := alignUp f.offset align
  let prefixFrag : List Block :=
    if f.offset < alignedOffset then [{ offset := f.offset, size := alignedOffset - f.offset }] else []
  let allocBlk : Block := { offset := alignedOffset, size := reqSize }
  let suffixFrag : List Block :=
    if alignedOffset + reqSize < f.endAddr then
      [{ offset := alignedOffset + reqSize, size := f.endAddr - (alignedOffset + reqSize) }]
    else []
  have hmod : allocBlk.offset % align = 0 := alignUp_mod_zero f.offset align
  have hsz : allocBlk.size = reqSize := rfl
  have hal_lo : lb ≤ allocBlk.offset := Nat.le_trans hflo hge
  have hal_hi : allocBlk.endAddr ≤ heapSize := by
    simp only [allocBlk, Block.endAddr] at hfit hfEnd ⊢
    omega
  have hrest_ge : ∀ y ∈ rest, f.endAddr ≤ y.offset := fun y hy =>
    (SortedDisjointFrom_mem_ge hrestSorted y hy).1
  have hsorted_new : SortedDisjointFrom lb (prefixFrag ++ suffixFrag ++ rest) := by
    dsimp only [prefixFrag, suffixFrag]
    by_cases hp : f.offset < alignedOffset <;> by_cases hs : alignedOffset + reqSize < f.endAddr
    · simp only [hp, hs, ↓reduceIte, List.cons_append, List.nil_append]
      refine ⟨hflo, by simp only; omega, ?_, by simp only; omega, ?_⟩
      · simp only [Block.endAddr]; omega
      · have hend : ({ offset := alignedOffset + reqSize, size := f.endAddr - (alignedOffset + reqSize) } : Block).endAddr = f.endAddr := by
          simp only [Block.endAddr] at hs ⊢; omega
        rw [hend]
        exact hrestSorted
    · simp only [hp, hs, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
      refine ⟨hflo, by simp only; omega, ?_⟩
      apply SortedDisjointFrom_weaken _ hrestSorted
      simp only [Block.endAddr] at hfit ⊢
      omega
    · simp only [hp, hs, ↓reduceIte, List.nil_append, List.cons_append]
      refine ⟨by simp only; omega, by simp only; omega, ?_⟩
      have hend : ({ offset := alignedOffset + reqSize, size := f.endAddr - (alignedOffset + reqSize) } : Block).endAddr = f.endAddr := by
        simp only [Block.endAddr] at hs ⊢; omega
      rw [hend]
      exact hrestSorted
    · simp only [hp, hs, ↓reduceIte, List.nil_append]
      apply SortedDisjointFrom_weaken _ hrestSorted
      simp only [Block.endAddr] at hfit ⊢
      omega
  have hinB_new : AllInBounds heapSize (prefixFrag ++ suffixFrag ++ rest) := by
    intro y hy
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · dsimp only [prefixFrag] at hy
      split at hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        simp only [Block.endAddr] at hfit hfEnd ⊢
        omega
      · cases hy
    · dsimp only [suffixFrag] at hy
      split at hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        simp only [Block.endAddr] at hfit hfEnd ⊢
        omega
      · cases hy
    · exact hinB y (by simp [hy])
  have hdisj_alloc : ∀ y ∈ prefixFrag ++ suffixFrag ++ rest, Block.disjoint allocBlk y := by
    intro y hy
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · dsimp only [prefixFrag] at hy
      split at hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        right
        simp only [allocBlk, Block.endAddr]; omega
      · cases hy
    · dsimp only [suffixFrag] at hy
      split at hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        left
        simp only [allocBlk, Block.endAddr]; omega
      · cases hy
    · left
      have hgeY := hrest_ge y hy
      simp only [allocBlk, Block.endAddr] at hfit hgeY ⊢
      omega
  have hdisj_ext : ∀ x : Block, Block.disjoint x f →
      Block.disjoint x allocBlk ∧ ∀ y ∈ prefixFrag ++ suffixFrag, Block.disjoint x y := by
    intro x hxf
    constructor
    · simp only [allocBlk, Block.disjoint, Block.endAddr] at hxf hfit ⊢
      omega
    · intro y hy
      simp only [List.mem_append] at hy
      rcases hy with hy | hy
      · dsimp only [prefixFrag] at hy
        split at hy
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy
          simp only [Block.disjoint, Block.endAddr] at hxf hfit ⊢
          omega
        · cases hy
      · dsimp only [suffixFrag] at hy
        split at hy
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy
          simp only [Block.disjoint, Block.endAddr] at hxf hfit ⊢
          omega
        · cases hy
  have hbytes : allocBlk.size + totalBytes (prefixFrag ++ suffixFrag ++ rest) = totalBytes (f :: rest) := by
    rw [totalBytes_append, totalBytes_append]
    simp only [totalBytes]
    dsimp only [prefixFrag, suffixFrag, allocBlk]
    by_cases hp : f.offset < alignedOffset <;> by_cases hs : alignedOffset + reqSize < f.endAddr <;>
      simp only [hp, hs, ↓reduceIte, totalBytes] <;>
      simp only [Block.endAddr] at hfit hp hs ⊢ <;>
      omega
  exact ⟨hmod, hsz, hal_lo, hal_hi, hsorted_new, hinB_new, hdisj_alloc, hdisj_ext, hbytes⟩

/-- Inductive correctness of `splitFreeList` preserving sortedness, bounds, disjointness, and bytes. -/
theorem splitFreeList_spec {lb heapSize reqSize align : Nat} {free free' : List Block} {blk : Block}
    (hreq : 0 < reqSize) (ha : 0 < align)
    (hsorted : SortedDisjointFrom lb free)
    (hinB : AllInBounds heapSize free)
    (hsplit : splitFreeList reqSize align free = some (blk, free')) :
    blk.offset % align = 0 ∧
    blk.size = reqSize ∧
    lb ≤ blk.offset ∧
    blk.endAddr ≤ heapSize ∧
    SortedDisjointFrom lb free' ∧
    AllInBounds heapSize free' ∧
    (∀ y ∈ free', Block.disjoint blk y) ∧
    (∀ x : Block, (∀ y ∈ free, Block.disjoint x y) →
      Block.disjoint x blk ∧ ∀ y ∈ free', Block.disjoint x y) ∧
    blk.size + totalBytes free' = totalBytes free := by
  induction free generalizing lb free' with
  | nil =>
    simp [splitFreeList] at hsplit
  | cons f rest ih =>
    unfold splitFreeList at hsplit
    dsimp only at hsplit
    by_cases hfit : alignUp f.offset align + reqSize ≤ f.endAddr
    · simp only [hfit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsplit
      rcases hsplit with ⟨rfl, rfl⟩
      have hspec := split_single_properties hreq ha hfit hsorted hinB
      rcases hspec with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9⟩
      intro x hxall
      have hxf : Block.disjoint x f := hxall f (by simp)
      have ⟨hxb, hxfrags⟩ := h8 x hxf
      refine ⟨hxb, ?_⟩
      intro y hy
      rw [List.mem_append] at hy
      rcases hy with hy | hy
      · exact hxfrags y hy
      · exact hxall y (by simp [hy])
    · simp only [hfit, ↓reduceIte] at hsplit
      cases hrec : splitFreeList reqSize align rest with
      | none =>
        rw [hrec] at hsplit
        cases hsplit
      | some res =>
        rcases res with ⟨allocBlk, rest'⟩
        rw [hrec] at hsplit
        simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
        rcases hsplit with ⟨rfl, rfl⟩
        rcases hsorted with ⟨hflo, hfpos, hrestSorted⟩
        have hrestInB : AllInBounds heapSize rest := fun y hy => hinB y (by simp [hy])
        have hsub := ih hrestSorted hrestInB hrec
        rcases hsub with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        refine ⟨h1, h2, ?_, h4, ⟨hflo, hfpos, h5⟩, ?_, ?_, ?_, ?_⟩
        · unfold Block.endAddr at h3; omega
        · intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hinB y (by simp)
          · exact h6 y hy
        · intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact Or.inr h3
          · exact h7 y hy
        · intro x hxall
          have hxf : Block.disjoint x f := hxall f (by simp)
          have ⟨hxb, hxrest'⟩ := h8 x (fun y hy => hxall y (by simp [hy]))
          refine ⟨hxb, ?_⟩
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hxf
          · exact hxrest' y hy
        · simp only [totalBytes]
          omega

theorem Heap.alloc_valid {h h' : Heap} {reqSize align : Nat} {blk : Block}
    (hv : ValidHeap h) (halloc : h.alloc reqSize align = some (blk, h')) :
    ValidHeap h' := by
  unfold Heap.alloc at halloc
  split at halloc
  · cases halloc
  · rename_i hnotZero
    have hreq : 0 < reqSize := by
      have hne : reqSize ≠ 0 := fun h0 => hnotZero (Or.inl h0)
      omega
    have ha : 0 < align := by
      have hne : align ≠ 0 := fun h0 => hnotZero (Or.inr h0)
      omega
    cases hsplit : splitFreeList reqSize align h.free with
    | none =>
      rw [hsplit] at halloc
      cases halloc
    | some res =>
      rcases res with ⟨b, free'⟩
      rw [hsplit] at halloc
      simp only [Option.some.injEq, Prod.mk.injEq] at halloc
      rcases halloc with ⟨rfl, rfl⟩
      have hspec := splitFreeList_spec hreq ha hv.free_sorted hv.free_inBounds hsplit
      rcases hspec with ⟨_, hsz, hlo, hinB, hfreeSorted, hfreeInB, hblkFreeDisj, hlivePres, hbytes⟩
      have hblkPos : 0 < b.size := by omega
      have hblkLiveDisj : ∀ x ∈ h.live, Block.disjoint b x := fun x hx =>
        Block.disjoint_symm (hlivePres x (fun y hy => hv.live_free_disjoint x hx y hy)).1
      refine ⟨?_, hfreeSorted, ?_, hfreeInB, ?_, ?_⟩
      · exact insertSorted_sorted hlo hblkPos hblkLiveDisj hv.live_sorted
      · intro x hx
        rw [insertSorted_mem] at hx
        rcases hx with rfl | hx
        · exact hinB
        · exact hv.live_inBounds x hx
      · intro x hx y hy
        rw [insertSorted_mem] at hx
        rcases hx with rfl | hx
        · exact hblkFreeDisj y hy
        · exact (hlivePres x (fun z hz => hv.live_free_disjoint x hx z hz)).2 y hy
      · simp only [insertSorted_totalBytes]
        have hcons := hv.byte_conservation
        omega

theorem Heap.alloc_aligned_and_sized {h h' : Heap} {reqSize align : Nat} {blk : Block}
    (hv : ValidHeap h) (halloc : h.alloc reqSize align = some (blk, h')) :
    blk.offset % align = 0 ∧ blk.size = reqSize ∧ 0 < blk.size := by
  unfold Heap.alloc at halloc
  split at halloc
  · cases halloc
  · rename_i hnotZero
    have hreq : 0 < reqSize := by
      have hne : reqSize ≠ 0 := fun h0 => hnotZero (Or.inl h0)
      omega
    have ha : 0 < align := by
      have hne : align ≠ 0 := fun h0 => hnotZero (Or.inr h0)
      omega
    cases hsplit : splitFreeList reqSize align h.free with
    | none => rw [hsplit] at halloc; cases halloc
    | some res =>
      rcases res with ⟨b, free'⟩
      rw [hsplit] at halloc
      simp only [Option.some.injEq, Prod.mk.injEq] at halloc
      rcases halloc with ⟨rfl, rfl⟩
      have hspec := splitFreeList_spec hreq ha hv.free_sorted hv.free_inBounds hsplit
      exact ⟨hspec.1, hspec.2.1, by omega⟩

theorem Heap.alloc_mem_live {h h' : Heap} {reqSize align : Nat} {blk : Block}
    (halloc : h.alloc reqSize align = some (blk, h')) :
    blk ∈ h'.live := by
  unfold Heap.alloc at halloc
  split at halloc
  · cases halloc
  · cases hsplit : splitFreeList reqSize align h.free with
    | none => rw [hsplit] at halloc; cases halloc
    | some res =>
      rcases res with ⟨b, free'⟩
      rw [hsplit] at halloc
      simp only [Option.some.injEq, Prod.mk.injEq] at halloc
      rcases halloc with ⟨rfl, rfl⟩
      exact (insertSorted_mem b b h.live).mpr (Or.inl rfl)

theorem Heap.alloc_inBounds {h h' : Heap} {reqSize align : Nat} {blk : Block}
    (hv : ValidHeap h) (halloc : h.alloc reqSize align = some (blk, h')) :
    blk.endAddr ≤ h.heapSize := by
  have hv' := Heap.alloc_valid hv halloc
  have hmem := Heap.alloc_mem_live halloc
  have hsize : h'.heapSize = h.heapSize := by
    unfold Heap.alloc at halloc
    split at halloc
    · cases halloc
    · cases hsplit : splitFreeList reqSize align h.free with
      | none => rw [hsplit] at halloc; cases halloc
      | some res =>
        rcases res with ⟨b, free'⟩
        rw [hsplit] at halloc
        simp only [Option.some.injEq, Prod.mk.injEq] at halloc
        rcases halloc with ⟨rfl, rfl⟩
        rfl
  rw [← hsize]
  exact hv'.live_inBounds blk hmem

theorem Heap.alloc_conserves_bytes {h h' : Heap} {reqSize align : Nat} {blk : Block}
    (hv : ValidHeap h) (halloc : h.alloc reqSize align = some (blk, h')) :
    totalBytes h'.live + totalBytes h'.free = h.heapSize ∧
    totalBytes h'.live = totalBytes h.live + reqSize := by
  have hv' := Heap.alloc_valid hv halloc
  have ⟨_, hsz, _⟩ := Heap.alloc_aligned_and_sized hv halloc
  unfold Heap.alloc at halloc
  split at halloc
  · cases halloc
  · cases hsplit : splitFreeList reqSize align h.free with
    | none => rw [hsplit] at halloc; cases halloc
    | some res =>
      rcases res with ⟨b, free'⟩
      rw [hsplit] at halloc
      simp only [Option.some.injEq, Prod.mk.injEq] at halloc
      rcases halloc with ⟨rfl, rfl⟩
      refine ⟨hv'.byte_conservation, ?_⟩
      simp only [insertSorted_totalBytes]
      omega

theorem removeLive_spec {lb heapSize offset : Nat} {live live' : List Block} {blk : Block}
    (hsorted : SortedDisjointFrom lb live)
    (hinB : AllInBounds heapSize live)
    (hrem : removeLive offset live = some (blk, live')) :
    blk ∈ live ∧
    lb ≤ blk.offset ∧
    0 < blk.size ∧
    blk.endAddr ≤ heapSize ∧
    SortedDisjointFrom lb live' ∧
    AllInBounds heapSize live' ∧
    (∀ x ∈ live', x ∈ live ∧ Block.disjoint blk x) ∧
    blk.size + totalBytes live' = totalBytes live := by
  induction live generalizing lb live' with
  | nil =>
    simp [removeLive] at hrem
  | cons b rest ih =>
    rcases hsorted with ⟨hblo, hbpos, hrestSorted⟩
    unfold removeLive at hrem
    split at hrem
    · simp only [Option.some.injEq, Prod.mk.injEq] at hrem
      rcases hrem with ⟨rfl, rfl⟩
      refine ⟨by simp, hblo, hbpos, hinB b (by simp), ?_, ?_, ?_, by simp [totalBytes]⟩
      · exact SortedDisjointFrom_weaken (by unfold Block.endAddr; omega) hrestSorted
      · intro x hx; exact hinB x (by simp [hx])
      · intro x hx
        refine ⟨by simp [hx], ?_⟩
        exact Or.inl (SortedDisjointFrom_mem_ge hrestSorted x hx).1
    · cases hrec : removeLive offset rest with
      | none => rw [hrec] at hrem; cases hrem
      | some res =>
        rcases res with ⟨removed, rest'⟩
        rw [hrec] at hrem
        simp only [Option.some.injEq, Prod.mk.injEq] at hrem
        rcases hrem with ⟨rfl, rfl⟩
        have hsub := ih hrestSorted (fun x hx => hinB x (by simp [hx])) hrec
        rcases hsub with ⟨hmem, hlo, hpos, hblkInB, hrest'Sorted, hrest'InB, hrest'Disj, hbytes⟩
        refine ⟨by simp [hmem], by unfold Block.endAddr at hlo; omega, hpos, hblkInB,
          ⟨hblo, hbpos, hrest'Sorted⟩, ?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hinB x (by simp)
          · exact hrest'InB x hx
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨by simp, Or.inr hlo⟩
          · have ⟨hxmem, hxdisj⟩ := hrest'Disj x hx
            exact ⟨by simp [hxmem], hxdisj⟩
        · simp only [totalBytes]
          omega

theorem Heap.freeBlock_valid {h h' : Heap} {offset : Nat}
    (hv : ValidHeap h) (hfree : h.freeBlock offset = some h') :
    ValidHeap h' := by
  unfold Heap.freeBlock at hfree
  cases hrem : removeLive offset h.live with
  | none => rw [hrem] at hfree; cases hfree
  | some res =>
    rcases res with ⟨blk, live'⟩
    rw [hrem] at hfree
    simp only [Option.some.injEq] at hfree
    subst hfree
    have hspec := removeLive_spec hv.live_sorted hv.live_inBounds hrem
    rcases hspec with ⟨hblkMem, hblkLo, hblkPos, hblkInB, hlive'Sorted, hlive'InB, hlive'Disj, hbytes⟩
    have hblkFreeDisj : ∀ y ∈ h.free, Block.disjoint blk y := fun y hy =>
      hv.live_free_disjoint blk hblkMem y hy
    have hinsSorted : SortedDisjointFrom 0 (insertSorted blk h.free) :=
      insertSorted_sorted hblkLo hblkPos hblkFreeDisj hv.free_sorted
    have hinsInB : AllInBounds h.heapSize (insertSorted blk h.free) := by
      intro y hy
      rw [insertSorted_mem] at hy
      rcases hy with rfl | hy
      · exact hblkInB
      · exact hv.free_inBounds y hy
    refine ⟨hlive'Sorted, coalesce_sorted _ hinsSorted, hlive'InB, coalesce_inBounds _ hinsInB, ?_, ?_⟩
    · intro x hx y hy
      have ⟨hxOrig, hxBlk⟩ := hlive'Disj x hx
      have hxPos : 0 < x.size := (SortedDisjointFrom_mem_ge hlive'Sorted x hx).2
      apply coalesce_disjoint_block hxPos (insertSorted blk h.free) _ y hy
      intro z hz
      rw [insertSorted_mem] at hz
      rcases hz with rfl | hz
      · exact Block.disjoint_symm hxBlk
      · exact hv.live_free_disjoint x hxOrig z hz
    · simp only [coalesce_totalBytes, insertSorted_totalBytes]
      have hcons := hv.byte_conservation
      omega

theorem Heap.freeBlock_strictlySeparated {h h' : Heap} {offset : Nat}
    (hv : ValidHeap h) (hfree : h.freeBlock offset = some h') :
    StrictlySeparated h'.free := by
  unfold Heap.freeBlock at hfree
  cases hrem : removeLive offset h.live with
  | none => rw [hrem] at hfree; cases hfree
  | some res =>
    rcases res with ⟨blk, live'⟩
    rw [hrem] at hfree
    simp only [Option.some.injEq] at hfree
    subst hfree
    have hspec := removeLive_spec hv.live_sorted hv.live_inBounds hrem
    rcases hspec with ⟨hblkMem, hblkLo, hblkPos, _, _, _, _, _⟩
    have hblkFreeDisj : ∀ y ∈ h.free, Block.disjoint blk y := fun y hy =>
      hv.live_free_disjoint blk hblkMem y hy
    have hinsSorted : SortedDisjointFrom 0 (insertSorted blk h.free) :=
      insertSorted_sorted hblkLo hblkPos hblkFreeDisj hv.free_sorted
    exact coalesce_strictlySeparated _ hinsSorted

theorem Heap.freeBlock_conserves_bytes {h h' : Heap} {offset : Nat}
    (hv : ValidHeap h) (hfree : h.freeBlock offset = some h') :
    totalBytes h'.live + totalBytes h'.free = h.heapSize := by
  have hv' := Heap.freeBlock_valid hv hfree
  unfold Heap.freeBlock at hfree
  cases hrem : removeLive offset h.live with
  | none => rw [hrem] at hfree; cases hfree
  | some res =>
    rcases res with ⟨blk, live'⟩
    rw [hrem] at hfree
    simp only [Option.some.injEq] at hfree
    subst hfree
    exact hv'.byte_conservation

private theorem totalBytes_add_lb_le_ub {lb ub : Nat} {bs : List Block}
    (hle : lb ≤ ub) (hsorted : SortedDisjointFrom lb bs) (hinB : AllInBounds ub bs) :
    totalBytes bs + lb ≤ ub := by
  induction bs generalizing lb with
  | nil =>
    simp [totalBytes]
    exact hle
  | cons b rest ih =>
    rcases hsorted with ⟨hblo, _, hrest⟩
    have hbend : b.endAddr ≤ ub := hinB b (by simp)
    have hrestInB : AllInBounds ub rest := fun x hx => hinB x (by simp [hx])
    have hsub := ih hbend hrest hrestInB
    simp only [totalBytes]
    unfold Block.endAddr at hsub hbend
    omega

/-- Zero-fragmentation full-drain theorem: whenever every live allocation has been freed
(`h.live = []`) on a non-empty valid heap with a coalesced free list (`StrictlySeparated h.free`),
the free list is guaranteed to be the single coalesced block `[{ offset := 0, size := h.heapSize }]`. -/
theorem ValidHeap.drain_coalesces_to_single_block {h : Heap} (hv : ValidHeap h)
    (hpos : 0 < h.heapSize) (hempty : h.live = []) (hsep : StrictlySeparated h.free) :
    h.free = [{ offset := 0, size := h.heapSize }] := by
  have hbytes : totalBytes h.free = h.heapSize := by
    have hc := hv.byte_conservation
    rw [hempty] at hc
    simp only [totalBytes, Nat.zero_add] at hc
    exact hc
  cases hfree : h.free with
  | nil =>
    rw [hfree] at hbytes
    simp [totalBytes] at hbytes
    omega
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hfree] at hbytes
      simp only [totalBytes, Nat.add_zero] at hbytes
      have haInB : a.endAddr ≤ h.heapSize := hv.free_inBounds a (by simp [hfree])
      unfold Block.endAddr at haInB
      have hzero : a.offset = 0 := by omega
      cases a with
      | mk off sz =>
        simp only at hzero hbytes
        subst hzero
        subst hbytes
        rfl
    | cons b tail =>
      have hsorted := hv.free_sorted
      have hinB := hv.free_inBounds
      rw [hfree] at hsorted hinB hsep hbytes
      rcases hsorted with ⟨halo, _, hblo, hbpos, htailSorted⟩
      rcases hsep with ⟨hgap, _⟩
      have hbEnd : b.endAddr ≤ h.heapSize := hinB b (by simp)
      have htailInB : AllInBounds h.heapSize (b :: tail) := fun x hx => hinB x (by simp [hx])
      have hbLe : b.offset ≤ h.heapSize := by
        simp only [Block.endAddr] at hbEnd
        omega
      have htailSorted' : SortedDisjointFrom b.offset (b :: tail) :=
        ⟨Nat.le_refl b.offset, hbpos, htailSorted⟩
      have hsub := totalBytes_add_lb_le_ub hbLe htailSorted' htailInB
      simp only [totalBytes] at hbytes hsub
      simp only [Block.endAddr] at hgap
      omega

end GpuSuballocVerify
