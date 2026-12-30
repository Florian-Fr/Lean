module

public import TopComb.NSWSpheres.Sphere

/-!
# Independent diagonal choices

For `m (d + 2) + 2` vertices on each path, select a subgrid of `m^d`
cells on upper diagonals. The maximal simplices of the original join
that survive on this subgrid encode all choices of triangulations.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres
open Tile

variable {d : ℕ} {x y z : Cell d} {i j r : Fin d} {n k l : ℤ} {a b t : Bool}
    {c : Cell d → Prop} {F G R : Finset (V d)}

variable {m : ℕ}

theorem Inside.downward (hx : Inside n x) (hy : Box n y) (h : ∀ j, y j ≤ x j) :
    Inside n y := by
  by_cases he : y = x
  · rwa [he]
  exact hy.block ((total_lt_of_le h he).trans_le hx.box.le)

theorem paths_present (hd : 2 ≤ d) (hx : Inside n x) (c : Cell d → Prop)
    (v) (hv : v ∈ cube x) : {v} ∈ sphere n c := by
  obtain ⟨⟨i, a⟩, _, rfl⟩ := mem_image.mp hv
  obtain ⟨j, hj⟩ : ∃ j : Fin d, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e)⟩
  let y := Function.update x j 0
  have hh : Inside n y := by
    apply Inside.downward hx
    · intro t
      have := hx.box t
      by_cases ht : t = j
      · subst t; simp [y]; omega
      simpa [y, ht] using hx.box t
    intro t
    by_cases ht : t = j
    · subst t; simp [y, (hx.box j).1]
    simp [y, ht]
  have hr : Rim n y j true := .inl ⟨hh, by simp [End, y]⟩
  refine generated_iff.mpr ⟨singleton_nonempty _, _, .inr hr.cap, singleton_subset_iff.mpr ?_⟩
  change endpt x i a ∈ _
  rw [show endpt x i a = endpt y i a by simp [endpt, y, hj]]
  exact endpoint_mem_side hj

theorem apex_present (hn : 0 < n) (hd : 2 ≤ d) (c : Cell d → Prop) :
    {ap (-1)} ∈ sphere n c := by
  let x : Cell d := fun _ => 0
  have hb : Box n x := by intro i; simp [x, hn.le]
  have hi : Inside n x := hb.block (by simp [x, total]; nlinarith)
  let i : Fin d := ⟨0, by omega⟩
  have hr : Rim n x i true := .inl ⟨hi, by simp [x, End]⟩
  exact generated_iff.mpr ⟨singleton_nonempty _, _, .inr hr.cap,
    singleton_subset_iff.mpr (mem_insert_self _ _)⟩

/-- A common ambient label set. -/
def support (d n : ℕ) : Finset (V d) :=
  (Icc (-1) ((d : ℤ) * (n + 1))).disjSum
    (univ ×ˢ Icc 0 ((n : ℤ) + 1))

theorem support_card (d n : ℕ) :
    (support d n).card = d * (n+1) + 2 + d * (n+2) := by
  simp only [support, card_disjSum, card_product, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1

theorem support_contains {v : V d} (hv : {v} ∈ sphere m c) : v ∈ support d m := by
  obtain ⟨_, T, ht, hs⟩ := generated_iff.mp hv
  have h := singleton_subset_iff.mp hs
  have hb : Box m T.x := by
    rcases ht with g | ⟨x, i, b, rfl, hr⟩
    · exact g.box
    exact hr.box
  rcases v with p | ⟨i, z⟩
  · change ap p ∈ T.face at h
    simp [support]
    rcases ht with g | ⟨x, i, b, rfl, hr⟩
    · have ha := g.ap_mem h
      have := ha.band.1
      have := ha.band.2
      unfold start at this
      constructor <;> nlinarith
    obtain rfl : p = -1 := Sum.inl.inj ((mem_insert.mp h).resolve_right ap_not_ridge)
    exact ⟨le_rfl, by nlinarith⟩
  have hs := pt_mem h
  have := hb i
  simp [support]; omega

/-- Cell switches on a Cartesian subgrid, one coordinate increased by one. -/
def switch (p : Fin d) (u : Fin d → Fin m) : Cell d :=
  fun i => (d + 2 : ℤ) * (u i).val + if i = p then 1 else 0

theorem switch_injective (p : Fin d) : Function.Injective (switch (m := m) p) := by
  intro u v e
  funext i
  have h := congrFun e i
  simp only [switch, add_left_inj] at h
  apply Fin.ext
  exact_mod_cast mul_left_cancel₀ (by omega : (d + 2 : ℤ) ≠ 0) h

theorem switch_box (p : Fin d) (u : Fin d → Fin m) :
    Box (↑(m * (d+2)) : ℤ) (switch p u) := by
  intro i
  have hi := (u i).isLt
  have hle : ((u i).val : ℤ) + 1 ≤ m := by omega
  have := mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ (d + 2 : ℤ))
  unfold switch; push_cast
  split_ifs <;> constructor <;> nlinarith

theorem switch_upper (p : Fin d) (u : Fin d → Fin m) :
    ∃ k, Block (↑(m * (d+2)) : ℤ) k (switch p u) ∧ total (switch p u) = stop d k := by
  let k := ∑ i, ((u i).val : ℤ)
  have he : total (switch p u) = stop d k := by
    simp [switch, total, sum_add_distrib, ← mul_sum, stop, start, k]; ring
  have hh := (switch_box p u).le
  have hb : start d k < stop d k := by unfold stop; omega
  exact ⟨k, ⟨switch_box p u, ⟨sum_nonneg fun _ _ => by positivity, by omega⟩, by omega,
    he.le⟩, he⟩

/-- A bit is set precisely when the horizontal simplex is present. -/
def pattern (p : Fin d) (t : (Fin d → Fin m) → Bool) (x : Cell d) : Prop :=
  ¬ ∃ u, x = switch p u ∧ t u = true

theorem read_pattern (hd : 2 ≤ d) (hm : 0 < m) (p : Fin d)
    (t : (Fin d → Fin m) → Bool) (u : Fin d → Fin m) :
    cube (switch p u) ∈ sphere (↑(m * (d+2)) : ℤ) (pattern p t) ↔ t u = true := by
  have hn : 0 < (↑(m * (d+2)) : ℤ) := by positivity
  obtain ⟨k, hx, he⟩ := switch_upper p u
  have htest := top_iff (F := cube (switch p u)) (c := pattern p t) hn hd
  rw [and_iff_left (cube_card _)] at htest
  rw [← htest, panel_cube]
  constructor
  · rintro ⟨l, hl, hh⟩
    obtain rfl := hx.unique hl
    by_contra h
    exact hh ⟨hx, .inl (fun ⟨v, eq, hv⟩ => h ((switch_injective p eq).symm ▸ hv))⟩
  intro h
  refine ⟨_, hx, fun ha => ?_⟩
  exact ha.onBand.elim (fun g => g ⟨u, rfl, h⟩) (fun g => g.2.ne he)

end TopComb.NSWSpheres
