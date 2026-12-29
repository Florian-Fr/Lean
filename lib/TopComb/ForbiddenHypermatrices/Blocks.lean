module

public import TopComb.ForbiddenHypermatrices.Patterns

@[expose] public section

/-!
# Blocks and projections

Contract the nonempty cubical blocks and record, within each block,
the positions of its entries relative to the block origin.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

/-- The block index of a point. -/
def block (s : ℕ) (x : ι → ℕ) (i : ι) := x i / s

/-- Coordinates relative to the origin of a block. -/
def offset (s : ℕ) (x : ι → ℕ) (i : ι) := x i % s

/-- The nonempty blocks. -/
def coarse (s : ℕ) (M : Finset (ι → ℕ)) := M.image (block s)

/-- The contents of a block. -/
def part (s : ℕ) (M : Finset (ι → ℕ)) (b : ι → ℕ) :=
  (M.filter (fun x => block s x = b)).image (offset s)

/-- A block whose projection along one axis contains the projected pattern. -/
def Wide (R : Pattern ι P) (S : Finset ι) (s : ℕ) (M : Finset (ι → ℕ)) (i : ι) (b : ι → ℕ) :=
  Contains R (S.erase i) ((part s M b).image (keep (S.erase i)))

variable {S : Finset ι} {M : Finset (ι → ℕ)} {R : Pattern ι P} {b : ι → ℕ}
  {s m : ℕ} {i : ι}

lemma card_blocks (s : ℕ) (M : Finset (ι → ℕ)) :
    #M = ∑ b ∈ coarse s M, #(part s M b) := by
  refine (card_eq_sum_card_fiberwise (f := block s) (t := coarse s M)
    (fun _ a => mem_image_of_mem _ a)).trans ?_
  refine sum_congr rfl fun b _ => (card_image_of_injOn ?_).symm
  intro x hx y hy e
  have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  ext i
  have d : x i / s = y i / s := congrFun eq i
  have r : x i % s = y i % s := congrFun e i
  calc
    x i = _ := (Nat.mod_add_div (x i) s).symm
    _ = y i := by rw [d, r, Nat.mod_add_div]

lemma coarse_cube (hs : 0 < s) (sub : M ⊆ cube S (m * s)) :
    coarse s M ⊆ cube S m := by
  intro b h
  obtain ⟨x, a, rfl⟩ := mem_image.mp h
  obtain ⟨c, z⟩ := mem_cube.mp (sub a)
  exact mem_cube.mpr ⟨fun j u => (Nat.div_lt_iff_lt_mul hs).mpr (c _ u),
    fun j u => by simp [block, z _ u]⟩

lemma part_cube (hs : 0 < s) (sub : M ⊆ cube S (m * s)) (b) :
    part s M b ⊆ cube S s := by
  intro y h
  obtain ⟨x, a, rfl⟩ := mem_image.mp h
  have z := (mem_cube.mp (sub (mem_filter.mp a).1)).2
  exact mem_cube.mpr ⟨fun _ _ => Nat.mod_lt _ hs, fun j u => by simp [offset, z _ u]⟩

lemma avoid_coarse (avoid : ¬Contains R S M) (s) : ¬Contains R S (coarse s M) := by
  rintro ⟨f, m, u⟩
  choose g a e using fun x => mem_image.mp (m x)
  refine avoid ⟨g, a, fun i hi x y lt => Nat.lt_of_div_lt_div (c := s) ?_⟩
  change block s (g x) i < block s (g y) i
  rw [e, e]
  exact u i hi x y lt

/-- A witness in a projected block lifts to an entry of the original matrix. -/
lemma lift_part {z : ι → ℕ} (h : z ∈ (part s M b).image (keep (S.erase i))) :
    ∃ x ∈ M, block s x = b ∧ keep (S.erase i) (offset s x) = z := by
  obtain ⟨_, y, rfl⟩ := mem_image.mp h
  obtain ⟨x, m, rfl⟩ := mem_image.mp y
  exact ⟨x, (mem_filter.mp m).1, (mem_filter.mp m).2, rfl⟩

/-- The size of every projected pattern in a column of blocks is bounded. -/
lemma wide_column (avoid : ¬Contains R S M) (W : Finset (ι → ℕ))
    (inj : Set.InjOn (fun b : ι → ℕ => b i) W)
    (eq : ∀ a ∈ W, ∀ b ∈ W, keep (S.erase i) a = keep (S.erase i) b)
    (f : P → ι → ℕ) (hw : ∀ b ∈ W, ∀ x, f x ∈ (part s M b).image (keep (S.erase i)))
    (inc : ∀ j ∈ S.erase i, ∀ x y, R j x < R j y → f x j < f y j) :
    #W ≤ Fintype.card P := by
  by_contra! h
  have le : Fintype.card P ≤ #(W.image fun b => b i) := (card_image_of_injOn inj).symm ▸ h.le
  let a := orderEmbOfCardLe _ le
  choose c mc ec using fun x : P => mem_image.mp (orderEmbOfCardLe_mem _ le (R i x))
  choose g mg eg proj using fun x => lift_part (hw (c x) (mc x) x)
  refine avoid ⟨g, mg, ?_⟩
  intro j hj x y lt
  by_cases same : j = i
  · subst j
    apply Nat.lt_of_div_lt_div (c := s)
    change block s (g x) i < block s (g y) i
    rw [eg, eg, ec, ec]
    exact a.strictMono lt
  have u := mem_erase.mpr ⟨same, hj⟩
  have div : g x j / s = g y j / s := by
    change block s (g x) j = block s (g y) j
    rw [eg, eg]
    exact keep_eq_iff.mp (eq _ (mc x) _ (mc y)) j u
  have modlt : g x j % s < g y j % s := by
    have ord := inc j u x y lt
    rw [← proj x, ← proj y] at ord
    simpa [keep, u, offset] using ord
  calc
    g x j = _ := (Nat.mod_add_div (g x j) s).symm
    _ < _ := Nat.add_lt_add_right modlt _
    _ = g y j := by rw [div, Nat.mod_add_div]

end TopComb.ForbiddenHypermatrices
