import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Weak homotopy equivalences from compact approximate inverses (for Lemma `lem:compare`)

`isWeakHomotopyEquivalence_of_approx`: let `f : X → Y` be a map such that every compact set
`s ⊆ Y` lies in a subspace `A ⊇ f(X)` carrying a map `g : A → X` with `g ∘ f ≃ id_X` and
`f ∘ g ≃ (A ↪ Y)`. Then `f` is a weak homotopy equivalence.

This is the form in which the proof of Lemma `lem:compare` of the manuscript compares a compact
space of laws with the zero slice: spheres and their homotopies in the weak topology lie in finite
subcomplexes `A`, and on those the laws give approximate inverses. Base points are handled by
transport along the tracks of the homotopies: the two homotopies combine to a self-homotopy of
`f`, whose transport fixes the image of `f` on homotopy groups.
-/

noncomputable section

open Set Topology ContinuousMap
open scoped unitInterval Topology.Homotopy

namespace SphericalRips.JoinDec

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Corestriction of a continuous map to a set containing its range. -/
def codR (f : C(X, Y)) (A : Set Y) (h : ∀ x, f x ∈ A) : C(X, A) :=
  ⟨fun x => ⟨f x, h x⟩, f.continuous.subtype_mk _⟩

/-- **Weak homotopy equivalences from approximate inverses on compact pieces.** -/
theorem isWeakHomotopyEquivalence_of_approx (f : C(X, Y))
    (happ : ∀ s : Set Y, IsCompact s → ∃ (A : Set Y) (hfA : ∀ x, f x ∈ A) (_ : s ⊆ A)
      (g : C(A, X)), (g.comp (codR f A hfA)).Homotopic (ContinuousMap.id X) ∧
        (f.comp g).Homotopic ⟨Subtype.val, continuous_subtype_val⟩) :
    f.IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨A, hfA, hsA, g, -, ⟨H⟩⟩ := happ {y} isCompact_singleton
    exact ⟨g ⟨y, hsA rfl⟩, ⟨H.evalAt ⟨y, hsA rfl⟩⟩⟩
  bijective n x := by
    constructor
    · intro c d hcd
      induction c using Quotient.inductionOn with | h γ₀ => ?_
      induction d using Quotient.inductionOn with | h γ₁ => ?_
      obtain ⟨HR⟩ : GenLoop.Homotopic (GenLoop.map f rfl γ₀) (GenLoop.map f rfl γ₁) :=
        Quotient.exact hcd
      obtain ⟨A, hfA, hsA, g, ⟨h⟩, -⟩ := happ (range HR) (isCompact_range HR.continuous)
      set a := codR f A hfA
      have hA : (HomotopyGroup.map (N := Fin n) a (rfl : a x = a x) ⟦γ₀⟧) =
          HomotopyGroup.map a rfl ⟦γ₁⟧ := by
        rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk]
        refine Quotient.sound ⟨{
          toFun := fun p => ⟨HR p, hsA (mem_range_self p)⟩
          continuous_toFun := HR.continuous.subtype_mk _
          map_zero_left := fun z => Subtype.ext (HR.apply_zero z)
          map_one_left := fun z => Subtype.ext (HR.apply_one z)
          prop' := fun t z hz => Subtype.ext (HR.prop t z hz) }⟩
      have hg := congrArg (HomotopyGroup.map (N := Fin n) g rfl) hA
      have eh := HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy (N := Fin n) h x
      set Th := TauCeti.homotopyGroupEquivOfPath (N := Fin n) (h.evalAt x)
      have key : ∀ c : HomotopyGroup (Fin n) X x,
          c = Th (HomotopyGroup.map g rfl (HomotopyGroup.map a rfl c)) := fun c => by
        have := congrFun eh c
        rw [HomotopyGroup.map_id_apply] at this
        exact this.trans (congrArg Th (HomotopyGroup.map_comp_apply g rfl a rfl c).symm)
      exact (key _).trans ((congrArg Th hg).trans (key _).symm)
    · intro c
      induction c using Quotient.inductionOn with | h γ => ?_
      obtain ⟨A, hfA, hsA, g, ⟨h⟩, ⟨H⟩⟩ := happ (range γ) (isCompact_range γ.1.continuous)
      set a := codR f A hfA
      let γ' : Ω^ (Fin n) A (a x) := ⟨⟨fun z => ⟨γ z, hsA (mem_range_self z)⟩,
        γ.1.continuous.subtype_mk _⟩, fun z hz => Subtype.ext (γ.2 z hz)⟩
      let incl : C(A, Y) := ⟨Subtype.val, continuous_subtype_val⟩
      have hγ : HomotopyGroup.map (N := Fin n) incl (rfl : incl (a x) = incl (a x)) ⟦γ'⟧ =
          ⟦γ⟧ := by
        rw [HomotopyGroup.map_mk]; rfl
      -- the homotopy `f ∘ g ∘ a ≃ f`
      let H' : ((f.comp g).comp a).Homotopy f :=
        { toFun := fun p => H (p.1, a p.2)
          continuous_toFun := H.continuous.comp (continuous_fst.prodMk
            (a.continuous.comp continuous_snd))
          map_zero_left := fun z => H.apply_zero (a z)
          map_one_left := fun z => H.apply_one (a z) }
      have eHa := HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy (N := Fin n)
        H (a x)
      have eH' := HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy (N := Fin n)
        H' x
      have eh := HomotopyGroup.map_eq_homotopyGroupEquivOfPath_comp_of_homotopy (N := Fin n) h x
      have hpath : H'.evalAt x = H.evalAt (a x) := Path.ext rfl
      rw [hpath] at eH'
      set T := TauCeti.homotopyGroupEquivOfPath (N := Fin n) (H.evalAt (a x))
      set Th := TauCeti.homotopyGroupEquivOfPath (N := Fin n) (h.evalAt x)
      set Tfh := TauCeti.homotopyGroupEquivOfPath (N := Fin n) ((h.evalAt x).map f.continuous)
      set E := T.symm.trans Tfh
      have hcompat : ∀ w, HomotopyGroup.map f rfl (Th w) = Tfh (HomotopyGroup.map f rfl w) :=
        fun w => TauCeti.map_homotopyGroupEquivOfPath f (h.evalAt x) w
      -- `E` fixes the image of `f`
      have hfix : ∀ z : HomotopyGroup (Fin n) X x,
          E (HomotopyGroup.map f rfl z) = HomotopyGroup.map f rfl z := by
        intro z
        have h1 : HomotopyGroup.map f rfl z =
            T (HomotopyGroup.map ((f.comp g).comp a) rfl z) := congrFun eH' z
        have h2 : z = Th (HomotopyGroup.map (g.comp a) rfl z) := by
          have := congrFun eh z
          rwa [HomotopyGroup.map_id_apply] at this
        have e1 : E (HomotopyGroup.map f rfl z) =
            Tfh (HomotopyGroup.map ((f.comp g).comp a) rfl z) :=
          (congrArg (fun w => Tfh (T.symm w)) h1).trans (congrArg Tfh (T.symm_apply_apply _))
        have e2 : Tfh (HomotopyGroup.map ((f.comp g).comp a) rfl z) =
            HomotopyGroup.map f rfl (Th (HomotopyGroup.map (g.comp a) rfl z)) :=
          (congrArg Tfh (HomotopyGroup.map_comp_apply f rfl (g.comp a) rfl z).symm).trans
            (hcompat _).symm
        exact e1.trans (e2.trans (congrArg (HomotopyGroup.map f rfl) h2.symm))
      set y₁ := HomotopyGroup.map (N := Fin n) g rfl (⟦γ'⟧ : HomotopyGroup (Fin n) A (a x))
      refine ⟨Th y₁, ?_⟩
      have h3 : (⟦γ⟧ : HomotopyGroup (Fin n) Y (f x)) = T (HomotopyGroup.map f rfl y₁) :=
        hγ.symm.trans ((congrFun eHa ⟦γ'⟧).trans
          (congrArg T (HomotopyGroup.map_comp_apply f rfl g rfl _).symm))
      have h4 : HomotopyGroup.map f rfl (Th y₁) = E ⟦γ⟧ :=
        (hcompat y₁).trans ((congrArg Tfh (T.symm_apply_apply _)).symm.trans
          (congrArg (fun w => Tfh (T.symm w)) h3.symm))
      exact E.injective ((hfix _).trans h4)

end SphericalRips.JoinDec
