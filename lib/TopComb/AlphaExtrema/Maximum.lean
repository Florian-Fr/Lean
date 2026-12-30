module

public import TopComb.AlphaExtrema.Equality

/-!
# Extremal Betti numbers on finite configurations

Equations (1) and (2) of arXiv:2409.05241 use maxima over all configurations
of a fixed cardinality. The bound by all chains gives attainment also for
coincident scales. A positive gap gives the sharper linear estimate.
-/

@[expose] public section

noncomputable section

open TopComb.PersistentCech TopComb.AlphaPersistence TopComb.SetChain
open scoped Classical

namespace TopComb.AlphaExtrema

variable {d : ℕ} (k : Type) [Field k] {s t : ℝ}

/-- The set of values at configurations of size `n`. -/
def values (F : Finset (EuclideanSpace ℝ (Fin d)) → ℕ) (n : ℕ) : Set ℕ :=
  {b | ∃ S, S.card = n ∧ F S = b}

/-- The extremal value, with supremum of the empty set taken to be zero. -/
def maximum (F : Finset (EuclideanSpace ℝ (Fin d)) → ℕ) (n : ℕ) : ℕ :=
  sSup (values F n)

theorem maximum_attained (F : Finset (EuclideanSpace ℝ (Fin d)) → ℕ) (n : ℕ)
    (h : ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n)
    {C : ℕ} (hc : ∀ S, S.card = n → F S ≤ C) :
    IsGreatest (values F n) (maximum F n) ∧ maximum F n ≤ C := by
  obtain ⟨S,hs⟩ := h
  have hne : (values F n).Nonempty := ⟨_,S,hs,rfl⟩
  have hu : C ∈ upperBounds (values F n) := by
    rintro _ ⟨T,ht,rfl⟩
    exact hc T ht
  exact ⟨⟨Nat.sSup_mem hne ⟨_,hu⟩,fun _ ha => le_csSup ⟨_,hu⟩ ha⟩,csSup_le hne hu⟩

theorem all_chains {α : Type} [Fintype α] [LinearOrder α]
    {K L : PreAbstractSimplicialComplex α} (h : K ≤ L) (p : ℕ) :
    persistentBetti k h p ≤ 2 ^ Fintype.card α := by
  refine (LinearMap.finrank_range_le _).trans
    ((Submodule.finrank_map_le (boundaries k (augFaces K) p).mkQ _).trans
      ((cycles k (augFaces K) p).finrank_le.trans ?_))
  rw [Module.finrank_finsupp_self,Fintype.card_finset]

/-- The Čech and Alpha extrema agree for the same scales and cardinality. -/
theorem maxima_eq (d n : ℕ) (hs : 0 ≤ s) (h : s ≤ t) (p : ℕ) :
    maximum (d := d) (fun S => alphaBetti k S s t h p) n =
      maximum (d := d) (fun S => cechBetti k S s t h p) n :=
  congrArg (fun F => maximum (d := d) F n) (funext fun S => alphaBetti_eq_cech k S hs h p)

/-- A common maximizing configuration exists, even for equal radii. -/
theorem common_maximizer (n : ℕ) (hs : 0 ≤ s) (h : s ≤ t) (p : ℕ)
    (hne : ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n ∧
      cechBetti k S s t h p = maximum (fun T => cechBetti k T s t h p) n (d := d) ∧
      alphaBetti k S s t h p = maximum (fun T => alphaBetti k T s t h p) n (d := d) := by
  have hb (S : Finset (EuclideanSpace ℝ (Fin d))) (hc : S.card = n) :
      cechBetti k S s t h p ≤ 2 ^ n := by
    let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
    exact (all_chains k (cech_mono S h) p).trans (by rw [Fintype.card_coe,hc])
  obtain ⟨S,hS,hc⟩ := (maximum_attained (fun T => cechBetti k T s t h p) n hne hb).1.1
  exact ⟨S,hS,hc,by rw [maxima_eq k d n hs,alphaBetti_eq_cech k S hs]; exact hc⟩

/-- In positive ambient dimension configurations exist for every cardinality. -/
theorem configurations (hd : 0 < d) (n : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n := by
  let : NeZero d := ⟨hd.ne'⟩
  exact Infinite.exists_subset_card_eq _ n

/-- The maximum in (2), for all positive initial radii at fixed ratio.
The same constant works for the three filtrations, independently of degree and field. -/
theorem linear_maxima (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (k : Type) [Field k] (p n : ℕ) (r : ℝ) (hr : 0 < r),
      let h : r ≤ (1 + ε) * r := by nlinarith
      maximum (d := d) (fun S => cechBetti k S r ((1 + ε) * r) h p) n ≤ C * n ∧
      maximum (d := d) (fun S => alphaBetti k S r ((1 + ε) * r) h p) n ≤ C * n ∧
      maximum (d := d) (fun S => ripsBetti k S r ((1 + ε) * r) h p) n ≤ C * n := by
  obtain ⟨C,hC⟩ := linear_bound_ratio.{0} d hε
  refine ⟨C,?_⟩
  intro k _ p n r hr h
  have bound := hC k
  have hn := configurations hd n
  have hc := (maximum_attained (fun S => cechBetti k S r ((1 + ε) * r) h p) n hn
    (C := C * n) fun S hs => (bound S p r hr).1.trans (by rw [hs])).2
  rw [maxima_eq k d n hr.le]
  exact ⟨hc,hc,(maximum_attained (fun S => ripsBetti k S r ((1 + ε) * r) h p) n hn
    (C := C * n) fun S hs =>
    (bound S p r hr).2.trans (by rw [hs])).2⟩

end TopComb.AlphaExtrema
