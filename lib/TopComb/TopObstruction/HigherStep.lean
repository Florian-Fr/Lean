module

public import TopComb.TopObstruction.BoundaryClass
public import TopComb.TopObstruction.Difference
public import TopComb.TopObstruction.RestrictStep
public import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex

@[expose] public section

/-!
# Extending equivariant maps by one dimension

At each step in the proof of Theorem 6.3 of arXiv:1502.02975, the obstruction cochain
on the orbit complex is a coboundary. Change the map on the interiors of the facets by
the negative of a primitive. The difference formula then makes the boundary maps
null-homotopic. Freeness permits the choices of changes and extensions to be made on
orbit representatives.
-/

noncomputable section

open AbstractSimplicialComplex

namespace TopComb.TopObstruction

open Layer

variable {G : Type*} [Group G] {ι : Type} [Fintype ι] [MulAction G ι]
  (K : AbstractSimplicialComplex ι) [Smith.IsRegularAction K G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousConstSMul G Y]
  (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
  (hact : ∀ g : G, (g • ContinuousMap.id Y).Homotopic (ContinuousMap.id Y))
  {n : ℕ} {f : (ι → ℝ) → Y}
  (hf : ContinuousOn f (Realization (AKS.skel (faceSet K) (n + 3))))
  (he : ∀ g : G, ∀ p ∈ Realization (AKS.skel (faceSet K) (n + 3)), f (AKS.pAct g p) = g • f p)

private theorem card_le (p : ObSimplex (n + 3)) : p.weights.support.card ≤ n + 3 :=
  (Finset.card_le_univ _).trans (Fintype.card_fin _).le

private def onFace (hf : ContinuousOn f (Realization (AKS.skel (faceSet K) (n + 3))))
    {x : Fin (n + 3) → ι} (hx : FaceTuple (faceSet K) x) :
    C(ObSimplex (n + 3), Y) :=
  ⟨fun p => f (embed x p), hf.comp_continuous (continuous_embed x)
    fun p => embed_mem_skel K hx p (card_le p)⟩

include hfree hact hf he in
private theorem modify [PathConnectedSpace Y] {A : Type} [AddCommGroup A]
    (c : C(Rim (n + 3), Y) → A) (hs : Function.Surjective c)
    (hh : ∀ f g, f.Homotopic g → c f = c g)
    (e : (Fin (n + 3) → ι) → A) (heq : ∀ (g : G) x, e (fun i => g • x i) = e x) :
    ∃ f' : (ι → ℝ) → Y, ∃ hf' : ContinuousOn f' (Realization (AKS.skel (faceSet K) (n + 3))),
      (∀ g : G, ∀ p ∈ Realization (AKS.skel (faceSet K) (n + 3)), f' (AKS.pAct g p) = g • f' p) ∧
      Set.EqOn f' f (Realization (AKS.skel (faceSet K) (n + 2))) ∧
      ∀ x : Fin (n + 3) → ι, ∀ hx : FaceTuple (faceSet K) x, StrictMono (orbitQuotMk G ∘ x) →
        Change c (onFace K hf hx) (onFace K hf' hx) (-e x) := by
  let P (x : Fin (n + 3) → ι) (v : C(ObSimplex (n + 3), Y)) :=
    ∃ u : C(ObSimplex (n + 3), Y), (∀ p, u p = f (embed x p)) ∧ Change c u v (-e x)
  have hP : ∀ (g : G) x F, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
      P x F → P (fun i => g • x i) (g • F) := by
    rintro g x F hx _ ⟨u, hu, H, hcH, hv, hw⟩
    refine ⟨g • u, fun p => ?_, g • H, ?_, fun p => congrArg (g • ·) (hv p),
      fun p hp => congrArg (g • ·) (hw p hp)⟩
    · rw [embed_smul, he g _ (embed_mem_skel K hx p (card_le p)), ← hu]
      rfl
    · rw [heq, ← hcH]
      exact hh _ _ ((hact g).comp (.refl H))
  have hsub : Realization (AKS.skel (faceSet K) (n + 2)) ⊆
      Realization (AKS.skel (faceSet K) (n + 3)) :=
    fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, Nat.le_succ_of_le hp.2.2.2⟩
  have hF : ∀ x, FaceTuple (faceSet K) x → StrictMono (orbitQuotMk G ∘ x) →
      ∃ F, P x F ∧ ∀ p : ObSimplex (n + 3), p.weights.support.card ≤ n + 2 →
        F p = f (embed x p) := by
    intro x hx _
    obtain ⟨v, hv, hb⟩ := exists_change c hs hh (onFace K hf hx) (-e x)
    exact ⟨v, ⟨_, fun _ => rfl, hv⟩, hb⟩
  obtain ⟨f', hf', he', hlow, hfaces⟩ := glue_step K hfree (hf.mono hsub)
    (fun g p hp => he g p (hsub hp)) P hP hF
  refine ⟨f', hf', he', hlow, fun x hx hxo => ?_⟩
  obtain ⟨v, ⟨u, hu, huv⟩, hv⟩ := hfaces x hx hxo
  rwa [show onFace K hf hx = u from (ContinuousMap.ext hu).symm,
    show onFace K hf' hx = v from ContinuousMap.ext hv]

private theorem onFace_facet {x : Fin (n + 4) → ι} (hx : FaceTuple (faceSet K) x)
    (i : Fin (n + 4)) (hi : FaceTuple (faceSet K) (x ∘ i.succAbove))
    (hf : ContinuousOn f (Realization (AKS.skel (faceSet K) (n + 3)))) :
    (restrictFace K hf hx).comp (Layer.facet i) = onFace K hf hi :=
  ContinuousMap.ext fun p => congrArg f (embed_comp x i.succAbove p).symm

/-- **One obstruction step in Theorem 6.3 of arXiv:1502.02975.** For a simply connected
target with each group element acting by a map homotopic to the identity, vanishing of
the cohomology of the orbit complex in degree `n + 3` with arbitrary abelian coefficients
allows passage from the `(n + 2)`-skeleton to the `(n + 3)`-skeleton. -/
theorem higher_step [SimplyConnectedSpace Y]
    (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
    (hact : ∀ g : G, (g • ContinuousMap.id Y).Homotopic (ContinuousMap.id Y))
    {n : ℕ}
    (hcoh : ∀ (A : Type) [AddCommGroup A],
      Subsingleton (Smith.relCohomology (K.quotient G) ⊥ ℤ (ModuleCat.of ℤ A) (n + 3)))
    (hf : ContinuousOn f (Realization (AKS.skel (faceSet K) (n + 3))))
    (he : ∀ g : G, ∀ p ∈ Realization (AKS.skel (faceSet K) (n + 3)), f (AKS.pAct g p) = g • f p) :
    ∃ f' : (ι → ℝ) → Y, ContinuousOn f' (Realization (AKS.skel (faceSet K) (n + 4))) ∧
      ∀ g : G, ∀ p ∈ Realization (AKS.skel (faceSet K) (n + 4)), f' (AKS.pAct g p) = g • f' p := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨c, hs, hz, hh, hc⟩ := exists_boundaryClass y n
  obtain ⟨e, heq, hcob⟩ := exists_correction K hfree hact hcoh hf he c hh hc
  obtain ⟨g, hg, hge, hl, hm⟩ := modify K hfree hact hf he c hs hh e heq
  have hfold (u : C(ObSimplex (n + 3), Y)) : c (u.comp (fold (n + 2))) = 0 :=
    (hz _).mpr (((id_nullhomotopic _).comp_right u).comp_left _)
  have hnull (x : Fin (n + 4) → ι) (hx : FaceTuple (faceSet K) x)
      (ho : StrictMono (orbitQuotMk G ∘ x)) : (restrictFace K hg hx).Nullhomotopic := by
    have heff := difference (c := c) hc hfold (restrictFace K hf hx) (restrictFace K hg hx)
      (fun p hp => hl (embed_mem_skel K hx p.1 (Nat.le_of_lt_succ hp)))
      (fun i => -e (x ∘ i.succAbove)) (fun i => by
        have hi : FaceTuple (faceSet K) (x ∘ i.succAbove) :=
          ⟨hx.1.comp (Fin.strictMono_succAbove i).injective, by
            obtain ⟨s, h, hxs⟩ := hx.2
            exact ⟨s, h, fun j => hxs _⟩⟩
        rw [onFace_facet K hx i hi hf, onFace_facet K hx i hi hg]
        exact hm _ hi (ho.comp (Fin.strictMono_succAbove i)))
    simp only [smul_neg, Finset.sum_neg_distrib, hcob x hx ho] at heff
    exact (hz _).mp ((sub_eq_iff_eq_add.mp heff).trans (neg_add_cancel _))
  obtain ⟨F, hF, hFe, -, -⟩ := glue_step K hfree hg hge (fun _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun x hx ho => by
      obtain ⟨v, hv⟩ := extend_rim (hnull x hx ho)
      exact ⟨v, trivial, fun p hp => hv ⟨p, hp⟩⟩)
  exact ⟨F, hF, hFe⟩

end TopComb.TopObstruction
