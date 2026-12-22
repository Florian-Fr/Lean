module

public import TopComb.Index.EquivHopf.LocalProduct

/-!
# Normalization of the product orientation by local cup products

The first coordinate is the normal coordinate. On closed factors the ordered
integral cross product of fundamental classes fixes the sign. Restriction along
a product of open embeddings preserves the same normalization.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology

namespace TopComb.EquivHopf

variable {M N X Y E F : Type}
  [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace E M] [ChartedSpace F N] [ChartedSpace E X] [ChartedSpace F Y]
  {p q n : ℕ}

attribute [local instance] prodModel

/-- The ordered product of the two local duals takes value one on the product
orientation. This condition fixes the sign without choosing coordinates. -/
def CupOriented (h : p + q = n) {x : M} {y : N}
    (s : LocalOrientation M x p) (t : LocalOrientation N y q)
    (w : LocalOrientation (M × N) (x, y) n) : Prop :=
  ∀ (a : PointClass x p) (b : PointClass y q),
    (pointPair x).singularKronecker ℤ p a s.val = 1 →
    (pointPair y).singularKronecker ℤ q b t.val = 1 →
    (pointPair (x, y)).singularKronecker ℤ n (pointCup h a b) w.val = 1

/-- The homology map of point pairs takes a restricted orientation back to the
original orientation. -/
theorem pointMap_comap_val {f : C(M, X)} (hf : IsOpenEmbedding f)
    (o : HomologicalOrientation X E p) (x : M) :
    TopPair.singularHomologyMap (pointMap hf x) intCoeff p (o.comap hf x).val =
      (o (f x)).val := by
  have hfx : f ⁻¹' {f x} ⊆ {x} := fun _ h => hf.injective h
  have h : localHomologyMap intCoeff f hfx p (o.comap hf x).val = (o (f x)).val := by
    rw [← HomologicalOrientation.localOrientationEquiv_comap_apply o hf x,
      IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_congr _ (ContinuousMap.ext fun _ => rfl : ⟨f, hf.continuous⟩ = f)]
  rw [localHomologyMap_def] at h
  exact h

/-- Evaluation of a local dual class commutes with open restriction. -/
theorem kronecker_comap_point {f : C(M, X)} (hf : IsOpenEmbedding f)
    (o : HomologicalOrientation X E p) (x : M) (a : PointClass (f x) p) :
    (pointPair x).singularKronecker ℤ p
        (TopPair.singularCohomologyMap (pointMap hf x) p a) (o.comap hf x).val =
      (pointPair (f x)).singularKronecker ℤ p a (o (f x)).val := by
  rw [TopPair.singularKronecker_naturality, ConcreteCategory.comp_apply, pointMap_comap_val]

/-- Every class evaluating to one on a restricted orientation is the restriction
of the ambient dual. -/
theorem dual_eq_restrict {f : C(M, X)} (hf : IsOpenEmbedding f)
    (o : HomologicalOrientation X E (finrank ℝ E)) (x : M)
    (a : PointClass x (finrank ℝ E))
    (ha : (pointPair x).singularKronecker ℤ _ a (o.comap hf x).val = 1) :
    ∃ b : PointClass (f x) (finrank ℝ E),
      (pointPair (f x)).singularKronecker ℤ _ b (o (f x)).val = 1 ∧
      a = TopPair.singularCohomologyMap (pointMap hf x) _ b := by
  let b := (o (f x)).cohomologyClass (chartAt E _) (mem_chart_source E _)
  have hb : (pointPair (f x)).singularKronecker ℤ _ b (o (f x)).val = 1 :=
    (o (f x)).kronecker_cohomologyClass _ _
  refine ⟨b, hb, ?_⟩
  apply (o.comap hf x).cohomology_ext (chartAt E x) (mem_chart_source E x)
  exact ha.trans ((kronecker_comap_point hf o x b).trans hb).symm

/-- Normalization is preserved by product charts. -/
theorem CupOriented.comap {f : C(M, X)} {g : C(N, Y)}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (s : HomologicalOrientation X E (finrank ℝ E))
    (t : HomologicalOrientation Y F (finrank ℝ F))
    (w : HomologicalOrientation (X × Y) (E × F) n)
    {h : finrank ℝ E + finrank ℝ F = n} (x : M) (y : N)
    (hc : CupOriented h (s (f x)) (t (g y)) (w (f x, g y))) :
    CupOriented h (s.comap hf x) (t.comap hg y)
      (w.comap (hf.prodMap hg) (x, y)) := by
  intro a b ha hb
  obtain ⟨a', ha', rfl⟩ := dual_eq_restrict hf s x a ha
  obtain ⟨b', hb', rfl⟩ := dual_eq_restrict hg t y b hb
  rw [← pointCup_restrict hf hg]
  exact (kronecker_comap_point (f := f.prodMap g) (hf.prodMap hg) w (x, y)
    (pointCup h a' b')).trans (hc a' b' ha' hb')

/-- Localization of the fundamental class of a compact oriented manifold. -/
theorem homologyπ_orientation [CompactSpace M] (s : HomologicalOrientation M E p)
    (hp : finrank ℝ E = p) (x : M) :
    (pointPair x).singularHomologyπ intCoeff p (s.fundamentalClass hp) = (s x).val := by
  have h := s.singularHomologyToLocalHomology_fundamentalClass hp x
  rw [singularHomologyToLocalHomology_eq_singularHomologyπ] at h
  exact h

/-- On a product of closed connected manifolds the ordered cross product
satisfies the local normalization at every point. -/
theorem cupOriented_prodOrientation
    [CompactSpace M] [ConnectedSpace M] [CompactSpace N] [ConnectedSpace N]
    (s : HomologicalOrientation M E (finrank ℝ E))
    (t : HomologicalOrientation N F (finrank ℝ F)) (x : M) (y : N) :
    CupOriented (p := finrank ℝ E) (q := finrank ℝ F) rfl
      (s x) (t y) (prodOrientation rfl rfl s t (x, y)) := by
  intro a b ha hb
  have h := pointCup_eval_intCross a b (s.fundamentalClass rfl) (t.fundamentalClass rfl)
    (by rw [homologyπ_orientation]; exact ha) (by rw [homologyπ_orientation]; exact hb)
  rw [← homologyπ_orientation _ finrank_prod, fundamentalClass_prodOrientation]
  exact h

/-- Compactify a positive-dimensional vector space in a sphere with the
same model space and choose an orientation of the sphere. -/
theorem exists_oriented_compactification (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (he : 0 < finrank ℝ E) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : ChartedSpace E S) (j : C(E, S)),
      IsOpenEmbedding j ∧ Nonempty (HomologicalOrientation S E (finrank ℝ E)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let V := EuclideanSpace ℝ (Fin (m + 1 + 1))
  let S := Metric.sphere (0 : V) 1
  have hv : finrank ℝ V = m + 1 + 1 := by simp [V]
  let : Fact (finrank ℝ V = m + 1 + 1) := ⟨hv⟩
  have : ConnectedSpace S := BoundaryDegree.connectedSpace_sphere (V := V) (m := m)
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hv
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E)
    (F := EuclideanSpace ℝ (Fin (m + 1))) (by rw [hm, finrank_euclideanSpace_fin])
  let : ChartedSpace E (EuclideanSpace ℝ (Fin (m + 1))) := e.toHomeomorph.chartedSpace
  let : ChartedSpace E S := ChartedSpace.comp E (EuclideanSpace ℝ (Fin (m + 1))) S
  let u : S := Classical.arbitrary S
  have hj := (stereographic' (m + 1) u).symm.isOpenEmbedding (stereographic'_target u)
  have hf := hj.comp e.toHomeomorph.isOpenEmbedding
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨_, hf.continuous⟩, hf, ?_⟩
  rw [hm]
  exact ⟨orientationOfFundamentalClass E (isFundamentalClass_sphereClass oV)⟩


/-- Every orientation on a connected open submanifold extends to some
orientation of the orientable ambient manifold. -/
theorem exists_orientation_extending [ConnectedSpace M] {f : M → X}
    (hf : IsOpenEmbedding f) (o : HomologicalOrientation M E (finrank ℝ E))
    (s : HomologicalOrientation X E (finrank ℝ E)) :
    ∃ w : HomologicalOrientation X E (finrank ℝ E), w.comap hf = o := by
  rcases HomologicalOrientation.eq_or_eq_neg rfl (s.comap hf) o with h | h
  · exact ⟨s, h.symm⟩
  · exact ⟨-s, (s.comap_neg hf).trans h.symm⟩

/-- Ordered local products admit simultaneous normalization on two connected
manifolds admitting open embeddings in closed orientable manifolds. -/
theorem exists_cupOriented_of_embeddings [ConnectedSpace M] [ConnectedSpace N]
    [CompactSpace X] [ConnectedSpace X] [CompactSpace Y] [ConnectedSpace Y]
    {f : C(M, X)} {g : C(N, Y)} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (oX : HomologicalOrientation X E (finrank ℝ E))
    (oY : HomologicalOrientation Y F (finrank ℝ F))
    (s : HomologicalOrientation M E (finrank ℝ E))
    (t : HomologicalOrientation N F (finrank ℝ F)) (h : finrank ℝ E + finrank ℝ F = n) :
    ∃ w : HomologicalOrientation (M × N) (E × F) n,
      ∀ x y, CupOriented h (s x) (t y) (w (x, y)) := by
  subst n
  obtain ⟨u, rfl⟩ := exists_orientation_extending hf s oX
  obtain ⟨v, rfl⟩ := exists_orientation_extending hg t oY
  refine ⟨(prodOrientation rfl rfl u v).comap (hf.prodMap hg), fun x y => ?_⟩
  exact CupOriented.comap hf hg u v _ x y (cupOriented_prodOrientation u v (f x) (g y))

/-- The ordered product of oriented vector spaces is normalized everywhere. -/
theorem exists_cupOriented_linear (he : 0 < finrank ℝ E) (hf : 0 < finrank ℝ F)
    (s : HomologicalOrientation E E (finrank ℝ E))
    (t : HomologicalOrientation F F (finrank ℝ F))
    (h : finrank ℝ E + finrank ℝ F = n) :
    ∃ w : HomologicalOrientation (E × F) (E × F) n,
      ∀ x y, CupOriented h (s x) (t y) (w (x, y)) := by
  obtain ⟨X, _, _, _, _, _, f, h₁, ⟨u⟩⟩ := exists_oriented_compactification E he
  obtain ⟨Y, _, _, _, _, _, g, h₂, ⟨v⟩⟩ := exists_oriented_compactification F hf
  exact exists_cupOriented_of_embeddings h₁ h₂ u v s t h

/-- The condition can be checked in any product of open charts. -/
theorem cupOriented_of_comap {f : C(M, X)} {g : C(N, Y)}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (s : HomologicalOrientation X E (finrank ℝ E))
    (t : HomologicalOrientation Y F (finrank ℝ F))
    (w : HomologicalOrientation (X × Y) (E × F) n)
    {h : finrank ℝ E + finrank ℝ F = n} (x : M) (y : N)
    (hc : CupOriented h (s.comap hf x) (t.comap hg y) (w.comap (hf.prodMap hg) (x, y))) :
    CupOriented h (s (f x)) (t (g y)) (w (f x, g y)) := by
  intro a b ha hb
  have h₁ := (kronecker_comap_point hf s x a).trans ha
  have h₂ := (kronecker_comap_point hg t y b).trans hb
  have hw := kronecker_comap_point (f := f.prodMap g) (hf.prodMap hg) w (x, y) (pointCup h a b)
  rw [pointCup_restrict hf hg] at hw
  exact hw.symm.trans (hc _ _ h₁ h₂)

end TopComb.EquivHopf
