namespace GpuSuballocVerify

/-- Power-of-two predicate for alignment and granularity parameters. -/
def isPow2 (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 ^ k

/-- Align `addr` down to the nearest multiple of `align` (mirrors `align_down` in
`Traverse-Research/gpu-allocator`, `src/allocator/free_list_allocator/mod.rs`). -/
def alignDown (addr align : Nat) : Nat :=
  (addr / align) * align

/-- Align `addr` up to the nearest multiple of `align` (mirrors `align_up` in
`Traverse-Research/gpu-allocator`, `src/allocator/free_list_allocator/mod.rs`). -/
def alignUp (addr align : Nat) : Nat :=
  ((addr + align - 1) / align) * align

theorem isPow2_pos {n : Nat} (h : isPow2 n) : 0 < n := by
  rcases h with ⟨k, rfl⟩
  exact Nat.two_pow_pos k

private theorem pow2_lt_pow2_of_lt {i j : Nat} (hlt : i < j) : 2 ^ i < 2 ^ j := by
  have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  rw [Nat.pow_succ] at hle
  omega

theorem pow2_le_pow2_iff {i j : Nat} : 2 ^ i ≤ 2 ^ j ↔ i ≤ j := by
  constructor
  · intro h
    match Nat.decLe i j with
    | isTrue hij => exact hij
    | isFalse hnot =>
      have hji : j < i := Nat.lt_of_not_ge hnot
      have hlt : 2 ^ j < 2 ^ i := pow2_lt_pow2_of_lt hji
      omega
  · intro h
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem isPow2_dvd_of_le {a b : Nat} (ha : isPow2 a) (hb : isPow2 b) (hle : a ≤ b) :
    a ∣ b := by
  rcases ha with ⟨i, rfl⟩
  rcases hb with ⟨j, rfl⟩
  have hij : i ≤ j := pow2_le_pow2_iff.mp hle
  refine ⟨2 ^ (j - i), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_cancel' hij]

theorem alignDown_le (addr align : Nat) : alignDown addr align ≤ addr := by
  unfold alignDown
  have h := Nat.div_add_mod addr align
  rw [Nat.mul_comm]
  omega

theorem alignDown_mod_zero (addr align : Nat) : alignDown addr align % align = 0 := by
  unfold alignDown
  exact Nat.mul_mod_left (addr / align) align

theorem alignUp_ge (addr align : Nat) (ha : 0 < align) : addr ≤ alignUp addr align := by
  unfold alignUp
  have hdiv := Nat.div_add_mod (addr + align - 1) align
  have hmod : (addr + align - 1) % align < align := Nat.mod_lt _ ha
  rw [Nat.mul_comm]
  omega

theorem alignUp_mod_zero (addr align : Nat) : alignUp addr align % align = 0 := by
  unfold alignUp
  exact Nat.mul_mod_left ((addr + align - 1) / align) align

theorem alignUp_padding_lt (addr align : Nat) (ha : 0 < align) :
    alignUp addr align - addr < align := by
  unfold alignUp
  have hdiv := Nat.div_add_mod (addr + align - 1) align
  rw [Nat.mul_comm]
  omega

theorem alignUp_eq_self_of_mod_zero (addr align : Nat) (ha : 0 < align)
    (hmod : addr % align = 0) : alignUp addr align = addr := by
  unfold alignUp
  have hdiv := Nat.div_add_mod addr align
  have hq : (addr + align - 1) / align = addr / align := by
    have h1 : addr + align - 1 = align * (addr / align) + (align - 1) := by omega
    rw [h1, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega : align - 1 < align)]
    omega
  rw [hq, Nat.mul_comm]
  omega

theorem alignUp_idempotent (addr align : Nat) (ha : 0 < align) :
    alignUp (alignUp addr align) align = alignUp addr align := by
  exact alignUp_eq_self_of_mod_zero (alignUp addr align) align ha (alignUp_mod_zero addr align)

theorem alignUp_mono {a b align : Nat} (hle : a ≤ b) :
    alignUp a align ≤ alignUp b align := by
  unfold alignUp
  have h1 : a + align - 1 ≤ b + align - 1 := by omega
  have h2 : (a + align - 1) / align ≤ (b + align - 1) / align := Nat.div_le_div_right h1
  exact Nat.mul_le_mul_right align h2

theorem alignUp_minimal {addr m align : Nat} (ha : 0 < align) (hle : addr ≤ m)
    (hm : m % align = 0) : alignUp addr align ≤ m := by
  calc
    alignUp addr align ≤ alignUp m align := alignUp_mono hle
    _ = m := alignUp_eq_self_of_mod_zero m align ha hm

theorem alignUp_gt_of_mod_pos (addr align : Nat) (ha : 0 < align) (hmod : 0 < addr % align) :
    addr < alignUp addr align := by
  have hge := alignUp_ge addr align ha
  have hne : alignUp addr align ≠ addr := by
    intro heq
    have hz := alignUp_mod_zero addr align
    rw [heq] at hz
    omega
  omega

theorem alignUp_preserves_dvd {addr a g : Nat} (hdvd : a ∣ g) :
    alignUp addr g % a = 0 := by
  unfold alignUp
  rcases hdvd with ⟨k, rfl⟩
  have h : ((addr + a * k - 1) / (a * k)) * (a * k) =
      (((addr + a * k - 1) / (a * k)) * k) * a := by
    rw [Nat.mul_comm a k, ← Nat.mul_assoc]
  rw [h]
  exact Nat.mul_mod_left _ a

end GpuSuballocVerify
