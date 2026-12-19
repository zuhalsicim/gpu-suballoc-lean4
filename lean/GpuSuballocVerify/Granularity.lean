import GpuSuballocVerify.Alignment

namespace GpuSuballocVerify

/-- Vulkan resource tiling classification mirrored from `AllocationType::{Linear, NonLinear}`
in `Traverse-Research/gpu-allocator` (`src/allocator/mod.rs`). -/
inductive ResourceTiling where
  | buffer
  | optimalImage
  deriving DecidableEq, Repr

/-- Two live allocations conflict under Vulkan `bufferImageGranularity` iff one is linear
(`buffer`) and the other is non-linear (`optimalImage`). Mirrors `has_granularity_conflict`
in `Traverse-Research/gpu-allocator` (`src/allocator/free_list_allocator/mod.rs`). -/
def hasGranularityConflict (a b : ResourceTiling) : Bool :=
  match a, b with
  | .buffer, .buffer => false
  | .optimalImage, .optimalImage => false
  | .buffer, .optimalImage => true
  | .optimalImage, .buffer => true

/-- Granularity page index containing byte address `addr`. -/
def pageIndex (addr gran : Nat) : Nat :=
  addr / gran

/-- Two nonempty ranges `[offsetA, offsetA + sizeA)` and `[offsetB, ...)` share a granularity
page at their boundary iff the last byte of A and first byte of B fall in the same page.
Mirrors `is_on_same_page` in `src/allocator/free_list_allocator/mod.rs`. -/
def onSamePage (offsetA sizeA offsetB gran : Nat) : Bool :=
  decide (pageIndex (offsetA + sizeA - 1) gran = pageIndex offsetB gran)

/-- Resolve a candidate offset against an immediately preceding live allocation whose last byte
is `prevEnd` and tiling is `prevKind`. If the tiling conflicts and the candidate starts on the
same granularity page as `prevEnd`, advance the candidate with `alignUp offset gran`. -/
def resolveGranularityOffset (prevEnd : Nat) (prevKind curKind : ResourceTiling)
    (offset gran : Nat) : Nat :=
  if hasGranularityConflict prevKind curKind = true ∧ pageIndex prevEnd gran = pageIndex offset gran then
    alignUp offset gran
  else
    offset

theorem hasGranularityConflict_symm (a b : ResourceTiling) :
    hasGranularityConflict a b = hasGranularityConflict b a := by
  cases a <;> cases b <;> rfl

theorem hasGranularityConflict_self (a : ResourceTiling) :
    hasGranularityConflict a a = false := by
  cases a <;> rfl

theorem pageIndex_eq_iff_alignDown_eq {a b gran : Nat} (hg : 0 < gran) :
    pageIndex a gran = pageIndex b gran ↔ alignDown a gran = alignDown b gran := by
  unfold pageIndex alignDown
  constructor
  · intro h
    rw [h]
  · intro h
    exact Nat.eq_of_mul_eq_mul_right hg h

theorem mod_pos_of_lt_and_same_page {prevEnd offset gran : Nat} (hg : 0 < gran)
    (hlt : prevEnd < offset) (hsame : pageIndex prevEnd gran = pageIndex offset gran) :
    0 < offset % gran := by
  unfold pageIndex at hsame
  have h1 := Nat.div_add_mod prevEnd gran
  have h2 := Nat.div_add_mod offset gran
  have hm1 : prevEnd % gran < gran := Nat.mod_lt _ hg
  rw [hsame] at h1
  omega

theorem alignUp_pageIndex_gt_of_mod_pos {offset gran : Nat} (hg : 0 < gran)
    (hmod : 0 < offset % gran) :
    pageIndex offset gran < pageIndex (alignUp offset gran) gran := by
  unfold pageIndex alignUp
  have hdiv := Nat.div_add_mod offset gran
  have hlt : offset % gran < gran := Nat.mod_lt _ hg
  have hq : (offset + gran - 1) / gran = offset / gran + 1 := by
    have hrewrite : offset + gran - 1 = gran * (offset / gran + 1) + (offset % gran - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hrewrite, Nat.mul_add_div hg, Nat.div_eq_of_lt (by omega : offset % gran - 1 < gran),
      Nat.add_zero]
  rw [hq, Nat.mul_div_cancel _ hg]
  omega

theorem granularity_bump_advances_page {prevEnd offset gran : Nat} (hg : 0 < gran)
    (hlt : prevEnd < offset) (hsame : pageIndex prevEnd gran = pageIndex offset gran) :
    pageIndex prevEnd gran < pageIndex (alignUp offset gran) gran := by
  have hmod := mod_pos_of_lt_and_same_page hg hlt hsame
  have hgt := alignUp_pageIndex_gt_of_mod_pos hg hmod
  rw [hsame]
  exact hgt

theorem resolveGranularityOffset_ge (prevEnd : Nat) (prevKind curKind : ResourceTiling)
    (offset gran : Nat) (hg : 0 < gran) :
    offset ≤ resolveGranularityOffset prevEnd prevKind curKind offset gran := by
  unfold resolveGranularityOffset
  split
  · exact alignUp_ge offset gran hg
  · exact Nat.le_refl offset

theorem resolveGranularityOffset_separates_conflict {prevEnd offset gran : Nat}
    {prevKind curKind : ResourceTiling} (hg : 0 < gran) (hlt : prevEnd < offset)
    (hconf : hasGranularityConflict prevKind curKind = true) :
    pageIndex prevEnd gran <
      pageIndex (resolveGranularityOffset prevEnd prevKind curKind offset gran) gran := by
  unfold resolveGranularityOffset
  split
  · rename_i hboth
    exact granularity_bump_advances_page hg hlt hboth.2
  · rename_i hnot
    have hneq : pageIndex prevEnd gran ≠ pageIndex offset gran := fun hsame =>
      hnot ⟨hconf, hsame⟩
    have hle : pageIndex prevEnd gran ≤ pageIndex offset gran :=
      Nat.div_le_div_right (Nat.le_of_lt hlt)
    omega

/-- Key soundness theorem matching `FreeListAllocator::allocate` in
`Traverse-Research/gpu-allocator` (`src/allocator/free_list_allocator/mod.rs:197-208`):
when both `align` and `gran` are powers of two and `prevEnd < offset`, resolving a
`bufferImageGranularity` conflict with a single `alignUp offset gran` preserves `align`-alignment.
Either `align ≤ gran` (so `align ∣ gran` and `alignUp offset gran` remains aligned to `align`) or
`gran < align` (so `offset % gran = 0`, which means `prevEnd` and `offset` are already on distinct
pages and no bump occurs). -/
theorem resolveGranularityOffset_preserves_pow2_align
    {prevEnd offset align gran : Nat} {prevKind curKind : ResourceTiling}
    (ha : isPow2 align) (hg : isPow2 gran) (hlt : prevEnd < offset)
    (haligned : offset % align = 0) :
    resolveGranularityOffset prevEnd prevKind curKind offset gran % align = 0 := by
  have hgPos : 0 < gran := isPow2_pos hg
  unfold resolveGranularityOffset
  match Nat.decLe align gran with
  | isTrue hle =>
    split
    · exact alignUp_preserves_dvd (isPow2_dvd_of_le ha hg hle)
    · exact haligned
  | isFalse hnot =>
    have hga : gran ≤ align := Nat.le_of_not_ge hnot
    have hdvd : gran ∣ align := isPow2_dvd_of_le hg ha hga
    rcases hdvd with ⟨k, hk⟩
    have hmodGran : offset % gran = 0 := by
      have hdiv := Nat.div_add_mod offset align
      rw [haligned, Nat.add_zero] at hdiv
      have hrew : offset = (k * (offset / align)) * gran := by
        calc
          offset = align * (offset / align) := hdiv.symm
          _ = (gran * k) * (offset / align) := by rw [hk]
          _ = gran * (k * (offset / align)) := by rw [Nat.mul_assoc]
          _ = (k * (offset / align)) * gran := by rw [Nat.mul_comm]
      rw [hrew]
      exact Nat.mul_mod_left _ gran
    have hneq : pageIndex prevEnd gran ≠ pageIndex offset gran := by
      intro hsame
      have hpos := mod_pos_of_lt_and_same_page hgPos hlt hsame
      omega
    split
    · rename_i hboth
      exact False.elim (hneq hboth.2)
    · exact haligned

/-- If the last byte of allocation A lies on a strictly earlier granularity page than the first
byte of allocation B, then no byte in A shares a granularity page with any byte in B. -/
theorem no_shared_granularity_page_of_separated
    {offsetA sizeA offsetB sizeB gran x y : Nat}
    (hsep : pageIndex (offsetA + sizeA - 1) gran < pageIndex offsetB gran)
    (hx_lo : offsetA ≤ x) (hx_hi : x < offsetA + sizeA)
    (hy_lo : offsetB ≤ y) (_hy_hi : y < offsetB + sizeB) :
    pageIndex x gran < pageIndex y gran := by
  have hx_le : x ≤ offsetA + sizeA - 1 := by omega
  have hpx : pageIndex x gran ≤ pageIndex (offsetA + sizeA - 1) gran :=
    Nat.div_le_div_right hx_le
  have hpy : pageIndex offsetB gran ≤ pageIndex y gran :=
    Nat.div_le_div_right hy_lo
  omega

/-- Combined Vulkan `bufferImageGranularity` safety theorem: any byte inside a preceding
conflicting allocation `[prevOffset, prevOffset + prevSize)` and any byte inside the resolved
following allocation `[resolved, resolved + curSize)` always lie on distinct granularity pages. -/
theorem resolved_conflict_disjoint_pages
    {prevOffset prevSize offset curSize gran x y : Nat}
    {prevKind curKind : ResourceTiling}
    (hg : 0 < gran)
    (horder : prevOffset + prevSize ≤ offset)
    (hconf : hasGranularityConflict prevKind curKind = true)
    (hx_lo : prevOffset ≤ x) (hx_hi : x < prevOffset + prevSize)
    (hy_lo : resolveGranularityOffset (prevOffset + prevSize - 1) prevKind curKind offset gran ≤ y)
    (hy_hi : y < resolveGranularityOffset (prevOffset + prevSize - 1) prevKind curKind offset gran + curSize) :
    pageIndex x gran ≠ pageIndex y gran := by
  have hlt : prevOffset + prevSize - 1 < offset := by omega
  have hsep := resolveGranularityOffset_separates_conflict hg hlt hconf
  have hstrict := no_shared_granularity_page_of_separated hsep hx_lo hx_hi hy_lo hy_hi
  omega

end GpuSuballocVerify
