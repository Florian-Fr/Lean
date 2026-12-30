module

public import TopComb.AlphaExtrema.Isomorphism
public import TopComb.AlphaPersistence.Bound

/-!
# Equality of Alpha and Čech persistence ranks

The two inclusions at the endpoints induce isomorphisms on reduced
homology. The commuting square identifies the two images.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex TopComb.Persistence TopComb.SetChain
open TopComb.HomologyInference TopComb.PersistentCech TopComb.AlphaPersistence
open scoped ContinuousMap Classical

namespace TopComb.AlphaExtrema

variable {α : Type} [LinearOrder α] (k : Type) [Field k]
  {K L M N : PreAbstractSimplicialComplex α}

theorem ranks (f : K ≤ L) (g : M ≤ N) (a : K ≤ M) (b : L ≤ N) (p : ℕ)
    (ha : Function.Surjective (inclusion k a p)) (hb : Function.Injective (inclusion k b p)) :
    persistentBetti k f p = persistentBetti k g p := by
  unfold persistentBetti
  rw [(Submodule.equivMapOfInjective _ hb (LinearMap.range (inclusion k f p))).finrank_eq,
    ← LinearMap.range_comp, AlphaPersistence.compose, ← AlphaPersistence.compose k a g,
    LinearMap.range_comp, LinearMap.range_eq_top.mpr ha, Submodule.map_top]

variable {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) {s t : ℝ}

/-- The canonical inclusion induces an isomorphism at each nonnegative scale. -/
theorem alpha_bijective [LinearOrder S] (ht : 0 ≤ t) (p : ℕ) :
    Function.Bijective (inclusion k (alpha_le S t) p) := by
  have hk (x : S) : {x} ∈ alpha S t := by
    refine mem_alphaFiltration.mpr ⟨Finset.singleton_nonempty _, x.val, ?_⟩
    intro i hi
    simp [Finset.mem_singleton.mp hi, ht, dist_nonneg]
  have hn := exists_homotopyEquiv_alphaFiltration_inclusion
    (Subtype.val : S → EuclideanSpace ℝ (Fin d)) t
  have ha := alphaFiltration_le_nerve (Subtype.val : S → EuclideanSpace ℝ (Fin d)) t
  have hs := on_sites hk (fun x => ha (hk x)) ha _ hn
  let A : AbstractSimplicialComplex S := ⟨alpha S t, hk⟩
  let B : AbstractSimplicialComplex S := ⟨_, fun x => ha (hk x)⟩
  have hnew : Function.Bijective (inclusion k ha p) := by
    apply reduced_bijective k (K := A) (L := B) ha p
    let Q : DecidableEq S → Prop := fun dec =>
      letI := dec
      ∃ e : A.Realization ≃ₕ B.Realization, e.toFun =
        (SimplicialMap.inclusion (K := A.toPreAbstractSimplicialComplex)
          (K' := B.toPreAbstractSimplicialComplex) ha).realizationMap
    have hq : Q (fun a b => Classical.propDecidable (a = b)) := hs
    have hq' (dec : DecidableEq S) : Q dec :=
      (congrArg Q (Subsingleton.elim _ dec)).mp hq
    exact hq' (LinearOrder.toDecidableEq (α := S))
  suffices aux : ∀ h : alpha S t ≤ cech S t, Function.Bijective (inclusion k h p) from
    aux _
  unfold cech
  rw [ambientCechComplex_univ_eq_nerve]
  exact fun _ => hnew

/-- The two persistent Betti numbers agree, including at coincident scales. -/
theorem alphaBetti_eq_cech (hs : 0 ≤ s) (h : s ≤ t) (p : ℕ) :
    alphaBetti k S s t h p = cechBetti k S s t h p := by
  let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  exact ranks k _ _ (alpha_le S s) (alpha_le S t) p
    (alpha_bijective k S hs p).2 (alpha_bijective k S (hs.trans h) p).1

end TopComb.AlphaExtrema
