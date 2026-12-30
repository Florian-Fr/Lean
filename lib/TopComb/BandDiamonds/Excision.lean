module

public import TopComb.BandDiamonds.Clipping
public import TopComb.Homology.ExcisiveCouple
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Excision for closed slabs at regular heights

Use the open chart around each interior endpoint to enlarge its side.
Each enlarged side retracts onto the original one. The intersection
retracts by two consecutive clippings, including when the two closed
bands meet in a single level set.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ} {a b c d : ℝ}
  (k : Type u) [Field k]

theorem Equivalent.chains {Z : TopCat.{u}} {A U : Set Z}
    (hAU : A ⊆ U) (h : Equivalent A U) :
    QuasiIso (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hAU)))
      (C := ModuleCat.{u} k) (ModuleCat.of k k)) := by
  obtain ⟨e,he⟩ := h
  have hi : e.toFun = ContinuousMap.inclusion hAU := ContinuousMap.ext fun x => Subtype.ext (he x)
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap,← hi]
  change IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
    (TopCat.ofHom e.toFun))
  rw [← e.singularHomologyIso_hom (ModuleCat.of k k) n]
  infer_instance

/-- A closed cover at two regular cuts is an excisive couple. -/
theorem excisive (hf : Continuous f) (ha : a ≤ b) (hbc : b ≤ c) (hd : c ≤ d)
    (hb : Regular f b) (hc : Regular f c) :
    IsExcisiveCouple (X := TopCat.of (space f a d)) (C := ModuleCat.{u} k)
      (ModuleCat.of k k) (part f a d (Iic c)) (part f a d (Ici b)) := by
  obtain ⟨l,r,hl,hr,⟨B⟩⟩ := hb
  obtain ⟨s,t,hs,ht,⟨C⟩⟩ := hc
  have hb : b ∈ Icc a d := ⟨ha,hbc.trans hd⟩
  have hc : c ∈ Icc a d := ⟨ha.trans hbc,hd⟩
  have hu : IsOpen (part f a d (Iio t)) :=
    isOpen_Iio.preimage (hf.comp continuous_subtype_val)
  have hv : IsOpen (part f a d (Ioi l)) :=
    isOpen_Ioi.preimage (hf.comp continuous_subtype_val)
  have hw : part f a d (Iio t) ∪ part f a d (Ioi l) = univ := by
    refine eq_univ_of_forall fun x => ?_
    exact (lt_or_ge (f x.val) t).imp id (fun h => ((hl.trans_le hbc).trans ht).trans_le h)
  refine IsExcisiveCouple.of_nhds _ hu hv hw
    (fun _ h => lt_of_le_of_lt h ht) (fun _ h => lt_of_lt_of_le hl h)
    (Equivalent.chains k _ ?_) (Equivalent.chains k _ ?_) (Equivalent.chains k _ ?_)
  · simpa only [inter_univ] using
      C.down hf (t := c) ⟨hs,ht⟩ hc convex_univ (mem_univ c)
  · simpa only [univ_inter] using
      B.up hf (t := b) ⟨hl,hr⟩ hb convex_univ (mem_univ b)
  · exact (B.up hf (t := b) ⟨hl,hr⟩ hb (convex_Iic c) hbc).trans
      (C.down hf (t := c) ⟨hs,ht⟩ hc (convex_Ioi l) (hl.trans_le hbc))

end TopComb.BandDiamonds
