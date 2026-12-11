module

public import TopComb.Prescribable.Defs
public import Mathlib.Tactic

@[expose] public section

/-!
# Color masses of barycentric coordinates

Equal total mass in every color, together with disjoint supports and at most
`r` vertices of each color, forces all `r` supports to be rainbow.
-/

noncomputable section

open Finset Set
open scoped BigOperators

namespace TopComb

/-- The sum of the barycentric coordinates belonging to a single color. -/
def colorMass {U K : Type*} [Fintype U] [DecidableEq K]
    (col : U → K) (x : U → ℝ) (k : K) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v => col v = k), x v

theorem colorMass_sum {U K : Type*} [Fintype U] [Fintype K] [DecidableEq K]
    (col : U → K) (x : U → ℝ) : ∑ k, colorMass col x k = ∑ v, x v := by
  classical
  simp only [colorMass, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem colorMass_nonneg {U K : Type*} [Fintype U] [DecidableEq K]
    (col : U → K) {x : U → ℝ} (hx : ∀ v, 0 ≤ x v) (k : K) :
    0 ≤ colorMass col x k := by
  classical
  exact Finset.sum_nonneg (fun v _ => hx v)

theorem continuous_colorMass {U K : Type*} [Fintype U] [DecidableEq K]
    (col : U → K) (k : K) : Continuous (fun x : U → ℝ => colorMass col x k) := by
  classical
  unfold colorMass
  exact continuous_finsetSum _ (fun v _ => continuous_apply v)

/-- On a rainbow support, the mass of an occupied color is the actual
barycentric coordinate of its unique supported vertex. -/
theorem colorMass_eq_coordinate {U K : Type*} [Fintype U] [DecidableEq K]
    (col : U → K) {x : U → ℝ} (hx : Set.InjOn col (supp x : Set U))
    {v : U} (hv : v ∈ supp x) : colorMass col x (col v) = x v := by
  classical
  unfold colorMass
  apply Finset.sum_eq_single v
  · intro u hu huv
    by_contra hu0
    exact huv (hx (mem_supp.mpr hu0) hv (Finset.mem_filter.mp hu).2)
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

/-- Color masses are affine functions of the simplex coordinates. -/
theorem colorMass_eq_affMap {N c : ℕ} (col : Fin (N + 1) → Fin (c + 1))
    (x : Fin (N + 1) → ℝ) :
    (fun k : Fin c => colorMass col x k.succ) =
      affMap (fun v k => if col v = k.succ then (1 : ℝ) else 0) x := by
  classical
  ext k
  simp [colorMass, affMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_filter, mul_ite]

/-- The omitted color coordinate is determined by the total mass, which is one. -/
theorem equal_colorMass_of_tail {N c r : ℕ}
    (col : Fin (N + 1) → Fin (c + 1))
    (x : Fin r → Fin (N + 1) → ℝ) (hx : ∀ i, x i ∈ Simplex N)
    (htail : ∀ i j, ∀ k : Fin c, colorMass col (x i) k.succ = colorMass col (x j) k.succ) :
    ∀ i j k, colorMass col (x i) k = colorMass col (x j) k := by
  intro i j k
  refine Fin.cases ?_ (fun k => htail i j k) k
  have hi : ∑ k, colorMass col (x i) k = 1 := (colorMass_sum col (x i)).trans (hx i).2
  have hj : ∑ k, colorMass col (x j) k = 1 := (colorMass_sum col (x j)).trans (hx j).2
  rw [Fin.sum_univ_succ] at hi hj
  have heq : ∑ k : Fin c, colorMass col (x i) k.succ =
      ∑ k : Fin c, colorMass col (x j) k.succ :=
    Finset.sum_congr rfl (fun k _ => htail i j k)
  linarith

/-- Disjoint simplex supports with equal color masses are rainbow when each
color has at most as many vertices as there are supports. -/
theorem supports_rainbow_of_equal_colorMass {N c r : ℕ}
    (col : Fin (N + 1) → Fin c)
    (hcol : ∀ k, (Finset.univ.filter (fun v => col v = k)).card ≤ r)
    (x : Fin r → Fin (N + 1) → ℝ) (hx : ∀ i, x i ∈ Simplex N)
    (hdisj : ∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j)))
    (heq : ∀ i j k, colorMass col (x i) k = colorMass col (x j) k) :
    ∀ i, Set.InjOn col (supp (x i) : Set _) := by
  classical
  intro i v hv w hw hvw
  let S : Fin r → Finset (Fin (N + 1)) := fun j =>
    (supp (x j)).filter (fun u => col u = col v)
  have hvS : v ∈ S i := Finset.mem_filter.mpr ⟨hv, rfl⟩
  have hwS : w ∈ S i := Finset.mem_filter.mpr ⟨hw, hvw.symm⟩
  have hvpos : 0 < x i v := lt_of_le_of_ne ((hx i).1 v) (Ne.symm (mem_supp.mp hv))
  have hpos : 0 < colorMass col (x i) (col v) := by
    exact Finset.sum_pos' (fun u _ => (hx i).1 u)
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hvpos⟩
  have hSne (j : Fin r) : (S j).Nonempty := by
    have hpj : 0 < colorMass col (x j) (col v) := by rw [heq j i]; exact hpos
    obtain ⟨u, hu, hupos⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun u _ => (hx j).1 u)).mp hpj
    exact ⟨u, Finset.mem_filter.mpr
      ⟨mem_supp.mpr (ne_of_gt hupos), (Finset.mem_filter.mp hu).2⟩⟩
  have hSdisj (j k : Fin r) (hjk : j ≠ k) : Disjoint (S j) (S k) :=
    (hdisj j k hjk).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcards : ∑ j, (S j).card ≤ r := by
    rw [← Finset.card_biUnion (fun j _ k _ hjk => hSdisj j k hjk)]
    apply (Finset.card_le_card ?_).trans (hcol (col v))
    intro u hu
    obtain ⟨j, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  by_contra hne
  have hcardi : 1 < (S i).card := by
    by_contra h
    exact hne (Finset.card_le_one.mp (by omega) v hvS w hwS)
  have hgt : r < ∑ j, (S j).card := by
    calc
      r = ∑ _j : Fin r, 1 := by simp
      _ < ∑ j, (S j).card := Finset.sum_lt_sum
        (fun j _ => (hSne j).card_pos) ⟨i, Finset.mem_univ _, hcardi⟩
  omega

end TopComb
