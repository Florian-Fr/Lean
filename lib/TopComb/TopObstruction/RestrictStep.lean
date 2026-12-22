module

public import TopComb.TopObstruction.Glue
public import TopComb.TopObstruction.Layer
public import TopComb.TopObstruction.AllCoefficients

@[expose] public section

/-!
# The obstruction cocycle of a map on a skeleton

Restricting a map on the `(m − 1)`-skeleton to the boundary of each `m`-simplex gives a
cochain of boundary classes. The alternating relation on the `(m − 1)`-skeleton of an
`(m + 1)`-simplex makes this a cocycle. For an equivariant map and an action on the target
by maps homotopic to the identity, the cocycle is invariant. Vanishing of the corresponding
cohomology of the quotient therefore supplies an invariant primitive, used to modify the
given map in Theorem 6.3 of arXiv:1502.02975.
-/

noncomputable section

open AbstractSimplicialComplex

namespace TopComb.TopObstruction

variable {ι : Type} [Fintype ι] (K : AbstractSimplicialComplex ι)
  {Y : Type} [TopologicalSpace Y]

/-- Pull a map on the `(m − 1)`-skeleton back to the corresponding skeleton of an ordered face. -/
def restrictFace {m : ℕ} {f : (ι → ℝ) → Y}
    (hf : ContinuousOn f (Realization (AKS.skel (faceSet K) m)))
    {k : ℕ} {x : Fin k → ι} (hx : FaceTuple (faceSet K) x) : C(Layer m k, Y) :=
  ⟨fun p => f (embed x p.1), hf.comp_continuous ((continuous_embed x).comp continuous_subtype_val)
    fun p => embed_mem_skel K hx p.1 p.2⟩

/-- Restricting to a subface amounts to relabelling barycentric coordinates. -/
theorem restrictFace_comp {m : ℕ} {f : (ι → ℝ) → Y}
    (hf : ContinuousOn f (Realization (AKS.skel (faceSet K) m)))
    {k l : ℕ} {x : Fin k → ι} (hx : FaceTuple (faceSet K) x)
    (a : Fin l → Fin k) (ha : FaceTuple (faceSet K) (x ∘ a)) :
    restrictFace K hf ha = (restrictFace K hf hx).comp (Layer.push m a) :=
  ContinuousMap.ext fun p => congrArg f (embed_comp x a p.1)

variable {G : Type*} [Group G] [MulAction G ι] [Smith.IsRegularAction K G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [MulAction G Y] [ContinuousConstSMul G Y]

/-- **An invariant primitive of the obstruction cocycle** in Theorem 6.3 of arXiv:1502.02975.
For an equivariant map on the `(n + 2)`-skeleton, the values of a homotopy invariant boundary
class satisfying the alternating relation are the coboundary of an invariant cochain if
degree `n + 3` cohomology vanishes on the quotient. -/
theorem exists_correction (hfree : ∀ (g : G) (v : ι), g • v = v → g = 1)
    (hact : ∀ g : G, (g • ContinuousMap.id Y).Homotopic (ContinuousMap.id Y)) {n : ℕ}
    (hcoh : ∀ (A : Type) [AddCommGroup A],
      Subsingleton (Smith.relCohomology (K.quotient G) ⊥ ℤ (ModuleCat.of ℤ A) (n + 3)))
    {f : (ι → ℝ) → Y} (hf : ContinuousOn f (Realization (AKS.skel (faceSet K) (n + 3))))
    (he : ∀ g : G, ∀ p ∈ Realization (AKS.skel (faceSet K) (n + 3)), f (AKS.pAct g p) = g • f p)
    {A : Type} [AddCommGroup A] (c : C(Rim (n + 3), Y) → A)
    (hh : ∀ f g, f.Homotopic g → c f = c g)
    (hc : ∀ F : C(Layer (n + 3) (n + 5), Y), ∑ i : Fin (n + 5),
      (-1 : ℤ) ^ i.val • c (F.comp (Layer.push (n + 3) i.succAbove)) = 0) :
    ∃ e : (Fin (n + 3) → ι) → A, (∀ (g : G) x, e (fun i => g • x i) = e x) ∧
      ∀ x : Fin (n + 4) → ι, ∀ hx : FaceTuple (faceSet K) x, StrictMono (orbitQuotMk G ∘ x) →
        ∑ j : Fin (n + 4), (-1 : ℤ) ^ j.val • e (x ∘ j.succAbove) = c (restrictFace K hf hx) := by
  classical
  let b (x : Fin (n + 4) → ι) := if hx : FaceTuple (faceSet K) x then
    c (restrictFace K hf hx) else 0
  have hb (x : Fin (n + 4) → ι) (hx : FaceTuple (faceSet K) x) :
      b x = c (restrictFace K hf hx) := by simp only [b, dite_eq_left hx]
  have hinv (g : G) (x : Fin (n + 4) → ι) (hx : FaceTuple (faceSet K) x) :
      b (fun i => g • x i) = b x := by
    have hg := hx.smul (freeCx_faceSet K hfree) g
    have h : restrictFace K hf hg = (g • ContinuousMap.id Y).comp (restrictFace K hf hx) := by
      refine ContinuousMap.ext fun p => ?_
      change f (embed (fun i => g • x i) p.1) = g • f (embed x p.1)
      rw [embed_smul, he g _ (embed_mem_skel K hx p.1 p.2)]
    rw [hb _ hg, hb _ hx, h]
    exact hh _ _ ((hact g).comp (.refl _))
  have hcycle (x : Fin (n + 5) → ι) (hx : FaceTuple (faceSet K) x) :
      ∑ i : Fin (n + 5), (-1 : ℤ) ^ i.val • b (x ∘ i.succAbove) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hc (restrictFace K hf hx))
    have hi : FaceTuple (faceSet K) (x ∘ i.succAbove) :=
      ⟨hx.1.comp (Fin.strictMono_succAbove i).injective, by
        obtain ⟨s, hs, hxs⟩ := hx.2
        exact ⟨s, hs, fun j => hxs _⟩⟩
    rw [hb _ hi, restrictFace_comp K hf hx i.succAbove hi]
  obtain ⟨e, hev, heδ⟩ := exists_primitive_of_subsingleton K (hcoh A) b
    (fun g x hx _ => hinv g x hx) (fun x hx _ => hcycle x hx)
  exact ⟨e, hev, fun x hx hxo => (heδ x hx hxo).trans (hb x hx)⟩

end TopComb.TopObstruction
