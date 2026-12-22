module

public import TopComb.Index.EquivHopf.CapNormalization
public import TopComb.Index.EquivHopf.OrientationGlue
import TopComb.Dimension.ManifoldDimension

/-!
# Ordered product orientations on topological manifolds

In charts the dual classes in the two factors single out a unique local
generator on the product. This makes the generators agree on overlaps.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology

namespace TopComb.EquivHopf

variable {M N E F : Type}
  [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace E M] [ChartedSpace F N]
  {n : ℕ}

omit [T2Space M] in
/-- Every point lies in a chart whose domain is the full model space. -/
theorem exists_full_chart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] (x : M) :
    ∃ f : C(E, M), IsOpenEmbedding f ∧ x ∈ range f := by
  obtain ⟨φ, hφ, v, hv⟩ := TopComb.isLocallyEuclideanAt_of_chartedSpace (E := E) x
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E)
    (F := EuclideanSpace ℝ (Fin (finrank ℝ E))) (by simp)
  have hj := hφ.comp e.toHomeomorph.isOpenEmbedding
  exact ⟨⟨_, hj.continuous⟩, hj, e.symm v, (congrArg φ (e.apply_symm_apply v)).trans hv⟩

/-- Two local generators satisfying the ordered pairing condition coincide. -/
theorem CupOriented.unique {x : M} {y : N} {h : finrank ℝ E + finrank ℝ F = n}
    {s : LocalOrientation M x (finrank ℝ E)} {t : LocalOrientation N y (finrank ℝ F)}
    {u v : LocalOrientation (M × N) (x, y) n}
    (hu : CupOriented h s t u) (hv : CupOriented h s t v) : u = v := by
  let a := s.cohomologyClass (chartAt E x) (mem_chart_source E x)
  let b := t.cohomologyClass (chartAt F y) (mem_chart_source F y)
  have ha : (pointPair x).singularKronecker ℤ _ a s.val = 1 :=
    s.kronecker_cohomologyClass _ _
  have hb : (pointPair y).singularKronecker ℤ _ b t.val = 1 :=
    t.kronecker_cohomologyClass _ _
  exact Subtype.ext (eq_orientation_of_kronecker_one v _ (hv a b ha hb) _ (hu a b ha hb))

variable (s : HomologicalOrientation M E (finrank ℝ E))
  (t : HomologicalOrientation N F (finrank ℝ F))
  (he : 0 < finrank ℝ E) (hf : 0 < finrank ℝ F) (h : finrank ℝ E + finrank ℝ F = n)

attribute [local instance] prodModel

include he hf in
/-- A product chart carries an orientation that is compatible at all points
of the chart. -/
theorem exists_cupOriented_chart {f : C(E, M)} {g : C(F, N)}
    (hu : IsOpenEmbedding f) (hv : IsOpenEmbedding g) :
    ∃ v : HomologicalOrientation (E × F) (E × F) n,
      ∀ x y, CupOriented h (s (f x)) (t (g y))
        ((hu.prodMap hv).localOrientationEquiv (x, y) n (v (x, y))) := by
  obtain ⟨v, hprod⟩ := exists_cupOriented_linear he hf (s.comap hu) (t.comap hv) h
  refine ⟨v, fun x y a b ha hb => ?_⟩
  have h₁ := (kronecker_comap_point hu s x a).trans ha
  have h₂ := (kronecker_comap_point hv t y b).trans hb
  have heval := hprod x y _ _ h₁ h₂
  erw [← pointCup_restrict hu hv, TopPair.singularKronecker_naturality,
    ConcreteCategory.comp_apply] at heval
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyMap_def]
  exact heval


include he hf in
/-- Around every point of a product a normalized orientation exists. -/
theorem exists_cupOriented_near (z : M × N) :
    ∃ (j : C(E × F, M × N)) (hj : IsOpenEmbedding j)
      (u : HomologicalOrientation (E × F) (E × F) n), z ∈ range j ∧
      ∀ y, CupOriented h (s (j y).1) (t (j y).2)
        (hj.localOrientationEquiv y n (u y)) := by
  obtain ⟨f, hu, x, hx⟩ := exists_full_chart E z.1
  obtain ⟨g, hv, y, hy⟩ := exists_full_chart F z.2
  obtain ⟨v, hprod⟩ := exists_cupOriented_chart s t he hf h hu hv
  exact ⟨f.prodMap g, hu.prodMap hv, v, ⟨(x, y), Prod.ext hx hy⟩,
    fun p => hprod p.1 p.2⟩

include he hf in
/-- The unique homological orientation normalized by local cup products.
Neither factor has to be compact or connected. -/
theorem existsUnique_cupOriented :
    ∃! w : HomologicalOrientation (M × N) (E × F) n,
      ∀ x y, CupOriented h (s x) (t y) (w (x, y)) := by
  classical
  choose j hj u hm ho using exists_cupOriented_near s t he hf h
  have hall (z : M × N) : ∃ a : LocalOrientation (M × N) z n,
      CupOriented h (s z.1) (t z.2) a := by
    obtain ⟨v, hv⟩ := hm z
    rw [← hv]
    exact ⟨_, ho z v⟩
  choose a ha using hall
  have hh (z : M × N) (p : E × F) :
      (hj z).localOrientationEquiv p n (u z p) = a (j z p) :=
    (ho z p).unique (ha (j z p))
  obtain ⟨w, hw⟩ := exists_orientation_of_local_transport (E := E × F)
    (fun z => range (j z)) (fun z => ⟨z, (hj z).isOpen_range.mem_nhds (hm z)⟩) a
    fun z _ _ γ => localOrientationTransport_of_range a (hj z) (u z) (hh z) γ
  refine ⟨w, fun x y => ?_, fun v hv => HomologicalOrientation.ext fun z => ?_⟩
  · rw [hw]
    exact ha (x, y)
  · rw [hw]
    exact (hv z.1 z.2).unique (ha z)

end TopComb.EquivHopf
