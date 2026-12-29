module

public import TopComb.AlgebraicHelly.Threshold
public import TopComb.AlgebraicHelly.Parity
public import TopComb.AlgebraicHelly.Sharp
public import TopComb.AlgebraicHelly.Slices

/-! # Colorful discrete Helly theorems, arXiv:1508.02380 -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} {S : Set E}
  {k h : ℕ}

theorem restrict_many (hb : Bound (Many S k) h) {K : Set E} (hc : Convex ℝ K) :
    Bound (Many (S ∩ K) k) h := by
  intro J U s hu ht
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · exact ht _ (Subset.refl _) (by simp)
  let V := fun j => K ∩ U j
  have hv : Many S k (cut V s) := by
    apply hb V s (fun j hj => hc.inter (hu j hj))
    intro t hts hle
    obtain ⟨w,hw,hm⟩ := ht t hts hle
    refine ⟨w,hw,fun x hx => ?_⟩
    obtain ⟨⟨hs,hk⟩,ha⟩ := hm x hx
    exact ⟨hs,fun j hj => ⟨hk,ha j hj⟩⟩
  obtain ⟨w,hw,hm⟩ := hv
  refine ⟨w,hw,fun x hx => ?_⟩
  obtain ⟨hs,ha⟩ := hm x hx
  exact ⟨⟨hs,(ha i hi).1⟩,fun j hj => (ha j hj).2⟩

/-- Corollary 5.4, quantitative form for locally finite sets. Compact restriction
by all rainbow witnesses suffices even if the color classes contain unbounded sets. -/
theorem discrete_color (hs : DiscreteSet S) (hb : Bound (Many S k) h)
    (hk : 0 < k) (hh : 0 < h) : Colorable (Many S k) h := by
  intro J fj hj F hf hc hr
  let X := ∀ i, ↥(F i)
  have hx (x : X) := hr (fun i => (x i).val) (fun i => (x i).property)
  unfold Many at hx
  choose w hw using hx
  let A := univ.biUnion w
  let K := convexHull ℝ (A : Set E)
  have hfin := hs K (A.finite_toSet.isCompact_convexHull ℝ)
  have ho : Orderable (Many (S ∩ K) k) := by
    simpa using order_finite hfin.toFinset hk
  have hinc : Increasing (Many (S ∩ K) k) := fun {_ _} _ _ h => many_mono h
  have hr' (g : J → Set E) (hg : ∀ i, g i ∈ F i) : Many (S ∩ K) k (cut g univ) := by
    let x : X := fun i => ⟨g i,hg i⟩
    refine ⟨w x,(hw x).1,fun y hy => ?_⟩
    obtain ⟨hy',hm⟩ := (hw x).2 y hy
    exact ⟨⟨hy',subset_convexHull ℝ (A : Set E)
      (mem_biUnion.mpr ⟨x,mem_univ _,hy⟩)⟩,hm⟩
  obtain ⟨i,t,ht,hm⟩ := colorful hinc ho hh
    (restrict_many hb (convex_convexHull ..)) hj F hf hc hr'
  exact ⟨i,t,ht,fun x hx => ⟨(hm x hx).1.1,(hm x hx).2⟩⟩

/-- A finite positive Helly number exists and the property is colorful at its
least positive bound. -/
def LeastColor (P : Set E → Prop) := ∃ n, 0 < n ∧ Bound P n ∧
  (∀ m, 0 < m → Bound P m → n ≤ m) ∧ Colorable P n

theorem least_discrete (hs : DiscreteSet S) (hk : 0 < k) (hb : Bound (Many S k) h) :
    LeastColor (Many S k) := by
  have hex : ∃ n, 0 < n ∧ Bound (Many S k) n := by
    refine ⟨h+1,Nat.succ_pos _,?_⟩
    intro J U s hc ht
    exact hb U s hc fun t hts hle => ht t hts (by omega)
  obtain ⟨hn,hh⟩ := Nat.find_spec hex
  exact ⟨_,hn,hh,fun _ hm hm' => Nat.find_min' hex ⟨hm,hm'⟩,discrete_color hs hh hk hn⟩

/-- Corollary 5.4(1), intersection with a discrete set of finite Helly number. -/
theorem hit_color (hs : DiscreteSet S) (hb : Bound (Hit S) h) : LeastColor (Hit S) := by
  rw [← many_one] at hb ⊢
  exact least_discrete hs one_pos hb

/-- Corollary 5.4(3), any positive number of points outside a union of translates. -/
theorem difference_color {d : ℕ} [Fintype I] (H : I → AddSubgroup (Fin d → ℤ))
    (o : I → Fin d → ℤ) (hk : 0 < k) :
    LeastColor (Many (outside fun i => translate (H i) (o i)) k) :=
  least_discrete (discrete_grid (S := outside fun i => translate (H i) (o i))
    fun _ hx => hx.1) hk (h := triangleMax (Fintype.card I + (k-1)) * 2^d)
    (by intro J U; exact quantitative (fun i => translate_coset (H i) (o i)) U)

/-- Corollary 5.4(2), any positive number of integer points. -/
theorem lattice_color (d : ℕ) (hk : 0 < k) : LeastColor (Many (lattice d) k) := by
  simpa [outside] using difference_color (d := d) (I := Empty) (fun _ => ⊥) (fun _ => 0) hk

end TopComb.AlgebraicHelly
