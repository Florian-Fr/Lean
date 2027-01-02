import TopComb.Connectivity.WeakEquivalenceCompact

/-!
# Gap criterion, I: weak homotopy equivalences from compact lifts

A map `f : X → Y` is a weak
homotopy equivalence as soon as it is compared, through weak homotopy equivalences
`ι_X : X → X̂`, `ι_Y : Y → Ŷ` and a map `f̂ : X̂ → Ŷ` with `f̂ ∘ ι_X = ι_Y ∘ f`, with weak homotopy
equivalences `e : W₀ → W` *on compact pieces*: for compact `C' ⊆ X` and `C ⊆ Y` with
`f(C') ⊆ C` there are lifts `λ₀ : C' → W₀`, `λ : C → W` and maps `μ₀ : W₀ → X̂`, `μ : W → Ŷ`
with `μ₀ ∘ λ₀ = ι_X`, `μ ∘ λ = ι_Y`, `e ∘ λ₀ = λ ∘ f` and `f̂ ∘ μ₀ = μ ∘ e`
(`isWeakHomotopyEquivalence_of_compactLifts`).

For the gap criterion, `X` and `Y` are the weak realizations `|VR(S^n; r)|` and `|VR(S^n; s)|`,
`X̂` and `Ŷ` their metric thickenings (compared by the library equivalence), and `W₀ → W` the
inclusion of two levels of the labeled non-merging law spaces of `RipsMWGapLab`.

The proof uses only that homotopy groups are detected on compact subsets
(`exists_mk_of_isCompact`, `exists_isCompact_map_eq`).
-/

noncomputable section

open Set Topology
open scoped Topology.Homotopy unitInterval

namespace SphericalRips.MWGap

universe u v u' v' w

variable {N : Type}

/-- The inclusion of a subset into a larger one, as a continuous map. -/
def incl {Y : Type*} [TopologicalSpace Y] {C D : Set Y} (h : C ⊆ D) : C(C, D) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- **Homotopy classes come from compact subsets.** Every class of `π_N(Y, y)` is the image of a
class of `π_N(C, y)` for a compact set `C ∋ y`. -/
theorem exists_mk_of_isCompact {Y : Type*} [TopologicalSpace Y] {y : Y}
    (a : HomotopyGroup N Y y) :
    ∃ (C : Set Y) (_ : IsCompact C) (hy : y ∈ C) (α : HomotopyGroup N C ⟨y, hy⟩),
      HomotopyGroup.map (ContinuousMap.subtypeVal C) rfl α = a := by
  induction a using Quotient.inductionOn with | h p => ?_
  refine ⟨range p.1 ∪ {y}, (isCompact_range p.1.continuous).union isCompact_singleton,
    Or.inr rfl, ?_⟩
  obtain ⟨p', hp'⟩ := TopComb.exists_genLoop_map_eq (j := ContinuousMap.subtypeVal _)
    IsEmbedding.subtypeVal (y' := (⟨y, Or.inr rfl⟩ : ↥(range p.1 ∪ {y}))) rfl p
    (by intro z hz; obtain ⟨t, rfl⟩ := hz; exact ⟨⟨p.1 t, Or.inl ⟨t, rfl⟩⟩, rfl⟩)
  exact ⟨⟦p'⟧, by rw [HomotopyGroup.map_mk, hp']; rfl⟩

/-- **Equalities of homotopy classes happen on compact subsets.** If two classes of `π_N(C, y)`,
`C` compact, become equal in `Y`, they become equal in `π_N(D, y)` for a compact `D ⊇ C`. -/
theorem exists_isCompact_map_eq {Y : Type*} [TopologicalSpace Y] {C : Set Y} (hC : IsCompact C)
    {y : C} {α β : HomotopyGroup N C y}
    (h : HomotopyGroup.map (ContinuousMap.subtypeVal C) rfl α =
      HomotopyGroup.map (ContinuousMap.subtypeVal C) rfl β) :
    ∃ (D : Set Y) (_ : IsCompact D) (hCD : C ⊆ D),
      HomotopyGroup.map (incl hCD) rfl α = HomotopyGroup.map (incl hCD) rfl β := by
  induction α using Quotient.inductionOn with | h p => ?_
  induction β using Quotient.inductionOn with | h q => ?_
  rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk] at h
  obtain ⟨H⟩ : (GenLoop.map (ContinuousMap.subtypeVal C) rfl p).1.HomotopicRel
      (GenLoop.map (ContinuousMap.subtypeVal C) rfl q).1 (Cube.boundary N) := Quotient.exact h
  have : CompactSpace (I × (N → I)) := inferInstance
  refine ⟨C ∪ range H.toContinuousMap, hC.union (isCompact_range H.continuous),
    subset_union_left, ?_⟩
  rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk]
  let H' : C(I × (N → I), ↥(C ∪ range H.toContinuousMap)) :=
    ⟨fun z => ⟨H z, Or.inr ⟨z, rfl⟩⟩, H.continuous.subtype_mk _⟩
  refine Quotient.sound ⟨⟨⟨H', fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩, ?_⟩⟩
  · exact (H.apply_zero z).trans (GenLoop.map_apply _ rfl p z)
  · exact (H.apply_one z).trans (GenLoop.map_apply _ rfl q z)
  · intro t z hz
    exact Subtype.ext ((H.eq_fst t hz).trans (GenLoop.map_apply _ rfl p z))

/-- Functoriality of induced maps, in the form used below: a composite of induced maps is the map
induced by any map equal to the composite, whatever the basepoint proofs. -/
theorem map_map {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {z : Z} (g : C(Y, Z)) (f : C(X, Y)) (k : C(X, Z)) (hk : g.comp f = k)
    (hf : f x = y) (hg : g y = z) (hkx : k x = z) (a : HomotopyGroup N X x) :
    HomotopyGroup.map g hg (HomotopyGroup.map f hf a) = HomotopyGroup.map k hkx a := by
  subst hk
  exact HomotopyGroup.map_comp_apply g hg f hf a

/-- **Weak homotopy equivalences from compact lifts.** Let `f̂ ∘ ι_X = ι_Y ∘ f` with `ι_X`, `ι_Y`
weak homotopy equivalences. Suppose that for all compact `C' ⊆ X`, `C ⊆ Y` with `f(C') ⊆ C`
there are a weak homotopy equivalence `e : W₀ → W`, maps `μ₀ : W₀ → X̂`, `μ : W → Ŷ` with
`f̂ ∘ μ₀ = μ ∘ e`, and lifts `λ₀ : C' → W₀`, `λ : C → W` with `μ₀ ∘ λ₀ = ι_X`, `μ ∘ λ = ι_Y` and
`e ∘ λ₀ = λ ∘ f`. Then `f` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_compactLifts {X : Type u} {Y : Type v} {X' : Type u'}
    {Y' : Type v'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
    [TopologicalSpace Y'] (f : C(X, Y)) (ιX : C(X, X')) (ιY : C(Y, Y')) (f' : C(X', Y'))
    (hX : ιX.IsWeakHomotopyEquivalence) (hY : ιY.IsWeakHomotopyEquivalence)
    (hc : f'.comp ιX = ιY.comp f)
    (h : ∀ (C' : Set X) (C : Set Y), IsCompact C' → IsCompact C → ∀ hfC : MapsTo f C' C,
      ∃ (W₀ W : Type w) (_ : TopologicalSpace W₀) (_ : TopologicalSpace W) (e : C(W₀, W))
        (μ₀ : C(W₀, X')) (μ : C(W, Y')) (l₀ : C(C', W₀)) (l : C(C, W)),
        e.IsWeakHomotopyEquivalence ∧ f'.comp μ₀ = μ.comp e ∧
        (∀ z, μ₀ (l₀ z) = ιX z) ∧ (∀ z, μ (l z) = ιY z) ∧
        ∀ (z : X) (hz : z ∈ C'), e (l₀ ⟨z, hz⟩) = l ⟨f z, hfC hz⟩) :
    f.IsWeakHomotopyEquivalence := by
  have hcx : ∀ z, f' (ιX z) = ιY (f z) := fun z => DFunLike.congr_fun hc z
  refine ⟨fun y => ?_, fun n x => ⟨fun a b hab => ?_, fun c => ?_⟩⟩
  · -- surjectivity on path components
    obtain ⟨W₀, W, _, _, e, μ₀, μ, l₀, l, he, hμ, -, hl, -⟩ := h ∅ {y} isCompact_empty
      isCompact_singleton (mapsTo_empty _ _)
    obtain ⟨w₀, hw₀⟩ := he.exists_joined (l ⟨y, rfl⟩)
    obtain ⟨z, hz⟩ := hX.exists_joined (μ₀ w₀)
    refine ⟨z, hY.joined_iff.1 ?_⟩
    have h1 : f' (μ₀ w₀) = μ (e w₀) := DFunLike.congr_fun hμ w₀
    rw [← hcx, ← hl ⟨y, rfl⟩]
    exact (hz.map f'.continuous).trans (h1 ▸ hw₀.map μ.continuous)
  · -- injectivity
    obtain ⟨Ca, hCa, hxa, α, hαa⟩ := exists_mk_of_isCompact a
    obtain ⟨Cb, hCb, hxb, β, hβb⟩ := exists_mk_of_isCompact b
    set C' := Ca ∪ Cb
    have hx' : x ∈ C' := Or.inl hxa
    let x' : C' := ⟨x, hx'⟩
    let α' : HomotopyGroup (Fin n) C' x' :=
      HomotopyGroup.map (incl (subset_union_left : Ca ⊆ C')) rfl α
    let β' : HomotopyGroup (Fin n) C' x' :=
      HomotopyGroup.map (incl (subset_union_right : Cb ⊆ C')) rfl β
    have hα : (HomotopyGroup.map (ContinuousMap.subtypeVal C') rfl α' : HomotopyGroup _ X x) = a :=
      (map_map (k := ContinuousMap.subtypeVal Ca) _ _ (ContinuousMap.ext fun _ => rfl) _ _ rfl
        α).trans hαa
    have hβ : (HomotopyGroup.map (ContinuousMap.subtypeVal C') rfl β' : HomotopyGroup _ X x) = b :=
      (map_map (k := ContinuousMap.subtypeVal Cb) _ _ (ContinuousMap.ext fun _ => rfl) _ _ rfl
        β).trans hβb
    rw [← hα, ← hβ] at hab ⊢
    -- the restriction of `f` to `C' → f(C')`
    have hC' : IsCompact C' := hCa.union hCb
    let fr : C(C', f '' C') := ⟨fun z => ⟨f z, mem_image_of_mem f z.2⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have e1 : ∀ γ : HomotopyGroup (Fin n) C' x',
        (HomotopyGroup.map (ContinuousMap.subtypeVal (f '' C')) rfl
          (HomotopyGroup.map fr rfl γ) : HomotopyGroup _ Y (f x)) =
          HomotopyGroup.map f rfl (HomotopyGroup.map (ContinuousMap.subtypeVal C') rfl γ) :=
      fun γ => (map_map (ContinuousMap.subtypeVal (f '' C')) fr
        (f.comp (ContinuousMap.subtypeVal C')) (ContinuousMap.ext fun _ => rfl) rfl rfl rfl γ).trans
        (map_map f (ContinuousMap.subtypeVal C') _ rfl rfl rfl rfl γ).symm
    have hab' := (e1 α').trans (hab.trans (e1 β').symm)
    obtain ⟨C, hC, hCD, hD⟩ := exists_isCompact_map_eq (hC'.image f.continuous) hab'
    have hmaps : MapsTo f C' C := fun z hz => hCD (mem_image_of_mem f hz)
    obtain ⟨W₀, W, _, _, e, μ₀, μ, l₀, l, he, -, hl₀, -, hel⟩ := h C' C hC' hC hmaps
    have heg : e.comp l₀ = l.comp ((incl hCD).comp fr) :=
      ContinuousMap.ext fun z => hel z.1 z.2
    have e2 : ∀ γ : HomotopyGroup (Fin n) C' x',
        (HomotopyGroup.map e rfl (HomotopyGroup.map l₀ rfl γ) : HomotopyGroup _ W (e (l₀ x'))) =
          HomotopyGroup.map l (hel x hx').symm
            (HomotopyGroup.map (incl hCD) rfl (HomotopyGroup.map fr rfl γ)) :=
      fun γ => (map_map e l₀ _ heg rfl rfl (hel x hx').symm γ).trans
        ((congrArg _ (map_map (incl hCD) fr _ rfl rfl rfl rfl γ)).trans
          (map_map l _ _ rfl rfl (hel x hx').symm (hel x hx').symm γ)).symm
    have key : HomotopyGroup.map l₀ rfl α' = HomotopyGroup.map l₀ rfl β' :=
      (he.bijective n (l₀ x')).1 ((e2 α').trans ((congrArg _ hD).trans (e2 β').symm))
    have hιl : μ₀.comp l₀ = ιX.comp (ContinuousMap.subtypeVal C') :=
      ContinuousMap.ext fun z => hl₀ z
    have e3 : ∀ γ : HomotopyGroup (Fin n) C' x',
        (HomotopyGroup.map ιX rfl (HomotopyGroup.map (ContinuousMap.subtypeVal C') rfl γ) :
          HomotopyGroup _ X' (ιX x)) =
          HomotopyGroup.map μ₀ (hl₀ x') (HomotopyGroup.map l₀ rfl γ) :=
      fun γ => (map_map ιX (ContinuousMap.subtypeVal C') _ rfl rfl rfl rfl γ).trans
        (map_map μ₀ l₀ _ hιl rfl (hl₀ x') rfl γ).symm
    exact (hX.bijective n x).1 ((e3 α').trans ((congrArg _ key).trans (e3 β').symm))
  · -- surjectivity
    obtain ⟨C₀, hC₀, hy₀, γ, hγc⟩ := exists_mk_of_isCompact c
    have hmaps : MapsTo f {x} C₀ := by rintro z rfl; exact hy₀
    obtain ⟨W₀, W, _, _, e, μ₀, μ, l₀, l, he, hμ, hl₀, hl, hel⟩ :=
      h {x} C₀ isCompact_singleton hC₀ hmaps
    let x' : ({x} : Set X) := ⟨x, mem_singleton x⟩
    have hb : l ⟨f x, hy₀⟩ = e (l₀ x') := (hel x (mem_singleton x)).symm
    obtain ⟨δ, hδ⟩ := (he.bijective n (l₀ x')).2 (HomotopyGroup.map l hb γ)
    obtain ⟨a, ha⟩ := (hX.bijective n x).2 (HomotopyGroup.map μ₀ (hl₀ x') δ)
    refine ⟨a, (hY.bijective n (f x)).1 ?_⟩
    have hμ' : μ (e (l₀ x')) = ιY (f x) := by rw [← hb]; exact hl _
    have s1 : (HomotopyGroup.map ιY rfl (HomotopyGroup.map f rfl a) :
        HomotopyGroup _ Y' (ιY (f x))) =
        HomotopyGroup.map f' (hcx x) (HomotopyGroup.map ιX rfl a) :=
      (map_map ιY f _ rfl rfl rfl rfl a).trans (map_map f' ιX _ hc rfl (hcx x) rfl a).symm
    have s2 : (HomotopyGroup.map f' (hcx x) (HomotopyGroup.map μ₀ (hl₀ x') δ) :
        HomotopyGroup _ Y' (ιY (f x))) = HomotopyGroup.map μ hμ' (HomotopyGroup.map e rfl δ) :=
      (map_map f' μ₀ _ hμ (hl₀ x') (hcx x) hμ' δ).trans (map_map μ e _ rfl rfl hμ' hμ' δ).symm
    have hlμ : μ.comp l = ιY.comp (ContinuousMap.subtypeVal C₀) := ContinuousMap.ext hl
    have s3 : (HomotopyGroup.map μ hμ' (HomotopyGroup.map l hb γ) :
        HomotopyGroup _ Y' (ιY (f x))) =
        HomotopyGroup.map ιY rfl (HomotopyGroup.map (ContinuousMap.subtypeVal C₀) rfl γ) :=
      (map_map μ l _ hlμ hb hμ' rfl γ).trans
        (map_map ιY (ContinuousMap.subtypeVal C₀) _ rfl rfl rfl rfl γ).symm
    rw [← hγc]
    exact s1.trans ((congrArg _ ha).trans (s2.trans ((congrArg _ hδ).trans s3)))

end SphericalRips.MWGap
