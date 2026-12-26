module

public import TopComb.SimpleHomotopyTypes.Extensions

/-!
# Two models of the attaching sphere

* `TopComb.SimpleHomotopy.att_iff_of_collapsesTo`: if the complex `T₂` collapses to an isomorphic
  copy of `T₁`, then attaching a cone over `T₂` and attaching a cone over `T₁` along the
  restriction give the same result;
* `TopComb.SimpleHomotopy.exists_sph_susp`: the boundary of an `(n + 1)`-dimensional simplex and
  the suspension of the boundary of an `n`-dimensional simplex are interchangeable as attaching
  spheres.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike

namespace TopComb.SimpleHomotopy

section Collapse

variable {τ₁ τ₂ α γ : Type} {T₁ : AbstractSimplicialComplex τ₁} {T₂ : AbstractSimplicialComplex τ₂}
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex γ}

/-- The cone attached along a simplicial map. -/
theorem att_simplicial [Finite τ₁] [d : DecidableEq τ₁] [DecidableEq α] (hK : K.faces.Finite)
    {f : τ₁ → α} (hf : MapsFaces f T₁.toPreAbstractSimplicialComplex K) :
    Att T₁ K (cls (polyMap f hf)) (attachCone f T₁.toPreAbstractSimplicialComplex K)
      (attachIncl f T₁.toPreAbstractSimplicialComplex K) := by
  have h₁ : Approx (T := T₁) 0 f (polyMap f hf) := ⟨hf, fun x => (congrArg (fun y =>
    (polyMap f hf y).1.1.support) (iterHomeo_zero T₁ x)).superset⟩
  have h₂ : SimpleUnder (attachIncl f T₁.toPreAbstractSimplicialComplex K) _ :=
    .refl (finite_attachCone (Set.toFinite T₁.faces) hK hf) _
  obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact Att.of_approx (T := T₁) (r := 0) hK h₁ (d' := fun a b => Classical.propDecidable (a = b)) h₂

/-- **Change of the attaching complex.** -/
theorem att_iff_of_collapsesTo [Finite τ₁] [Finite τ₂] [DecidableEq τ₂] {e : τ₁ → τ₂}
    (he : Function.Injective e)
    (h : CollapsesTo T₂.toPreAbstractSimplicialComplex (T₁.toPreAbstractSimplicialComplex.map e))
    (hK : K.faces.Finite) {ψ : Cls (Poly T₂.toPreAbstractSimplicialComplex) (Poly K)}
    {j : Cls (Poly K) (Poly L)} :
    Att T₂ K ψ L j ↔ Att T₁ K (ψ ⊚ cls (polyMap e (mapsFaces_of_map_le h.le))) L j := by
  classical
  obtain ⟨ρ, _, R, -, -, κ, f, -, h₁, -, -, -, -, hκ, -, -, -, hψ, -⟩ := exists_literal₂ hK ψ ψ
  have hf := mapsFaces_of_map_le h₁
  have hfe : MapsFaces (f ∘ e) T₁.toPreAbstractSimplicialComplex R :=
    hf.comp (mapsFaces_of_map_le h.le)
  have a₂ := (att_simplicial hκ.finite.2 hf).left (ψ := ψ) hκ hψ
  have a₁ := ((att_simplicial hκ.finite.2 hfe).right (
    simpleUnder_attachCone_of_collapsesTo (Set.toFinite T₂.faces)
    hκ.finite.2 hf e he h)).left (ψ := ψ ⊚ cls (polyMap e (mapsFaces_of_map_le h.le))) hκ
      (by rw [comp_comp_eq hψ, cls_polyMap_comp])
  exact ⟨fun h' => a₁.right (a₂.simpleUnder_same h'), fun h' => a₂.right (a₁.simpleUnder_same h')⟩

/-- Attaching a cone along a class and along its composite with an automorphism of the attached
complex give the same result. -/
theorem att_iff_of_automorphism [Finite τ₁] [DecidableEq τ₁] {e : τ₁ → τ₁}
    (he : Function.Injective e)
    (h : MapsFaces e T₁.toPreAbstractSimplicialComplex T₁.toPreAbstractSimplicialComplex)
    (hK : K.faces.Finite) {ψ : Cls (Poly T₁.toPreAbstractSimplicialComplex) (Poly K)}
    {j : Cls (Poly K) (Poly L)} :
    Att T₁ K ψ L j ↔ Att T₁ K (ψ ⊚ cls (polyMap e h)) L j := by
  have hle := map_le_of_mapsFaces h
  have h₁ : T₁.toPreAbstractSimplicialComplex.map e = T₁.toPreAbstractSimplicialComplex := by
    refine le_antisymm hle ?_
    have hfin : T₁.faces.Finite := Set.toFinite _
    have := Set.eq_of_subset_of_ncard_le (s := (fun s : Finset τ₁ => s.image e) '' T₁.faces)
      (t := T₁.faces) (Set.image_subset_iff.2 fun s hs => h s hs)
      (Set.ncard_image_of_injective _ (Finset.image_injective he)).ge hfin
    intro s hs
    obtain ⟨t, ht, rfl⟩ := this.superset hs
    exact mem_map_iff.2 ⟨t, ht, rfl⟩
  exact att_iff_of_collapsesTo (T₂ := T₁) he (by rw [h₁]) hK

end Collapse

/-! ### The boundary of a simplex and the suspension -/

section Sphere

variable (n : ℕ)

/-- A thickening of the boundary of the simplex on `Fin (n + 2)`: a second copy of the last vertex
is joined to the facet opposite to the last vertex. -/
def thickSph : AbstractSimplicialComplex (Fin (n + 2) ⊕ Unit) where
  faces := {s | s.Nonempty ∧ (∃ a, .inl a ∉ s) ∧ (.inr () ∈ s → .inl (Fin.last _) ∉ s)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, ⟨a, ha⟩, h⟩
    exact ⟨hs, fun t hts ht => ⟨ht, ⟨a, fun h => ha (hts h)⟩, fun h₁ h₂ => h (hts h₁) (hts h₂)⟩⟩
  singleton_mem x := by
    refine ⟨Finset.singleton_nonempty x, ?_, fun h h' => ?_⟩
    · by_cases h : x = .inl 0
      · exact ⟨1, fun h' => by simp [h] at h'⟩
      · exact ⟨0, fun h' => h (Finset.mem_singleton.1 h').symm⟩
    · cases (Finset.mem_singleton.1 h).trans (Finset.mem_singleton.1 h').symm

theorem mem_thickSph {s : Finset (Fin (n + 2) ⊕ Unit)} : s ∈ (thickSph n) ↔ s.Nonempty ∧
    (∃ a, .inl a ∉ s) ∧ (.inr () ∈ s → .inl (Fin.last _) ∉ s) := Iff.rfl

theorem collapsesTo_thickSph : CollapsesTo (thickSph n).toPreAbstractSimplicialComplex
    ((Sph (n + 1)).toPreAbstractSimplicialComplex.map (Sum.inl ∘ Subtype.val)) := by
  rw [map_sph Sum.inl_injective]
  have hmem : ∀ s, s ∈ thickSph n → .inr () ∉ s → s ∈ bdry (Finset.univ.image
      (Sum.inl : Fin (n + 2) → Fin (n + 2) ⊕ Unit)) := by
    rintro s ⟨h₁, ⟨a, ha⟩, -⟩ hs
    refine ⟨h₁, (Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨.inl a, by simp, ha⟩⟩
    rcases x with b | b
    · simp
    · exact (hs hx).elim
  have h0 : (0 : Fin (n + 2)) ≠ Fin.last _ := (Fin.last_pos).ne
  refine collapsesTo_of_exists_toggle (Set.toFinite _) (fun s hs => ?_) (fun _ => ()) monotone_const
    fun _ _ _ => ⟨.inl 0, fun ρ hρ hρ' _ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hs
    have h₃ : .inr () ∉ s := fun h => by simpa using h₂.subset h
    obtain ⟨x, hx, hxs⟩ := (Finset.ssubset_iff_of_subset h₂.subset).1 h₂
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨h₁, ⟨a, hxs⟩, fun h => (h₃ h).elim⟩
  · have h₁ : .inr () ∈ ρ := by
      by_contra h
      exact hρ' (hmem ρ hρ h)
    have h₂ := hρ.2.2 h₁
    have h₃ : .inr () ∈ ρ.erase (.inl 0) := Finset.mem_erase.2 ⟨by simp, h₁⟩
    refine ⟨⟨Finset.insert_nonempty _ _, ⟨Fin.last _, ?_⟩, fun _ => ?_⟩, rfl,
      mem_of_subset hρ (Finset.erase_subset _ _) ⟨_, h₃⟩, fun h => ?_, rfl⟩
    · simp [h0.symm, h₂]
    · simp [h0.symm, h₂]
    · simpa using h.2.subset h₃

/-- The vertices of the suspension in the thickening. -/
def suspVertex : {a : Fin (n + 1) // ({a} : Finset (Fin (n + 1))) ∈ bdry Finset.univ} ⊕ Bool →
    Fin (n + 2) ⊕ Unit :=
  Sum.elim (fun a => .inl a.1.castSucc) fun b => if b then .inr () else .inl (Fin.last _)

theorem suspVertex_injective : Function.Injective (suspVertex n) := by
  rintro (a | a | a) (b | b | b) h
  · exact congrArg _ (Subtype.ext (Fin.castSucc_injective _ (Sum.inl_injective h)))
  · exact ((Fin.castSucc_lt_last _).ne (Sum.inl_injective h)).elim
  · cases h
  · exact ((Fin.castSucc_lt_last _).ne (Sum.inl_injective h).symm).elim
  · rfl
  · cases h
  · cases h
  · cases h
  · rfl

theorem mem_map_suspVertex {s : Finset (Fin (n + 2) ⊕ Unit)} :
    s ∈ (susp (Sph n)).toPreAbstractSimplicialComplex.map (suspVertex n) ↔
      s.Nonempty ∧ (∃ a : Fin (n + 1), .inl a.castSucc ∉ s) ∧
        (.inr () ∈ s → .inl (Fin.last _) ∉ s) := by
  rw [mem_map_iff]
  constructor
  · rintro ⟨t, ⟨h₁, h₂, h₃⟩, rfl⟩
    refine ⟨h₁.image _, ?_, fun ha hb => ?_⟩
    · by_contra hcon
      push Not at hcon
      have key : ∀ a : Fin (n + 1), ∃ h, .inl ⟨a, h⟩ ∈ t := fun a => by
        obtain ⟨x, hx, hxa⟩ := Finset.mem_image.1 (hcon a)
        rcases x with b | b | b
        · have : b.1 = a := Fin.castSucc_injective _ (Sum.inl_injective hxa)
          subst this
          exact ⟨b.2, hx⟩
        · exact ((Fin.castSucc_lt_last _).ne (Sum.inl_injective hxa).symm).elim
        · cases hxa
      obtain ⟨h0, h0'⟩ := key 0
      have h₄ := (PreCx.mem_toCx _).1 (h₂ ⟨_, Finset.mem_toLeft.2 h0'⟩)
      refine h₄.2.ne (Finset.eq_univ_of_forall fun a => ?_)
      obtain ⟨h, h'⟩ := key a
      exact Finset.mem_map.2 ⟨⟨a, h⟩, Finset.mem_toLeft.2 h', rfl⟩
    · have hT : .inr true ∈ t := by
        rwa [← (suspVertex_injective n).mem_finset_image]
      have hF : .inr false ∈ t := by
        rwa [← (suspVertex_injective n).mem_finset_image]
      cases h₃ _ (Finset.mem_toRight.2 hT) _ (Finset.mem_toRight.2 hF)
  · rintro ⟨h₁, ⟨a, ha⟩, h₂⟩
    let _ := Fintype.ofFinite ({a : Fin (n + 1) // ({a} : Finset (Fin (n + 1))) ∈
      bdry Finset.univ} ⊕ Bool)
    have himg : (Finset.univ.filter fun x => suspVertex n x ∈ s).image (suspVertex n) = s := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ?_⟩
      suffices h : ∃ y, suspVertex n y = x by
        obtain ⟨y, rfl⟩ := h
        exact ⟨y, hx, rfl⟩
      rcases x with b | b
      · induction b using Fin.lastCases with
        | last => exact ⟨.inr false, rfl⟩
        | cast b =>
          refine ⟨.inl ⟨b, Finset.singleton_nonempty b, (Finset.subset_univ _).ssubset_of_ne
            fun h => ha ?_⟩, rfl⟩
          rwa [show a = b from Finset.mem_singleton.1 (h ▸ Finset.mem_univ a)]
      · exact ⟨.inr true, rfl⟩
    refine ⟨_, ⟨Finset.image_nonempty.1 (himg.symm ▸ h₁), fun h => ?_, ?_⟩, himg⟩
    · refine (PreCx.mem_toCx _).2 ⟨(Finset.map_nonempty).2 h, (Finset.subset_univ _).ssubset_of_ne
        fun h' => ha ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (h' ▸ Finset.mem_univ a)
      exact (Finset.mem_filter.1 (Finset.mem_toLeft.1 hb)).2
    · intro b hb c hc
      have hb' := (Finset.mem_filter.1 (Finset.mem_toRight.1 hb)).2
      have hc' := (Finset.mem_filter.1 (Finset.mem_toRight.1 hc)).2
      cases b <;> cases c
      · rfl
      · exact (h₂ hc' hb').elim
      · exact (h₂ hb' hc').elim
      · rfl

theorem collapsesTo_thickSph_susp : CollapsesTo (thickSph n).toPreAbstractSimplicialComplex
    ((susp (Sph n)).toPreAbstractSimplicialComplex.map (suspVertex n)) := by
  refine collapsesTo_of_exists_toggle (Set.toFinite _) (fun s hs => ?_) (fun _ => ()) monotone_const
    fun _ _ _ => ⟨.inr (), fun ρ hρ hρ' _ => ?_⟩
  · obtain ⟨h₁, ⟨a, h₂⟩, h₃⟩ := (mem_map_suspVertex n).1 hs
    exact ⟨h₁, ⟨_, h₂⟩, h₃⟩
  · rw [mem_map_suspVertex] at hρ' ⊢
    obtain ⟨h₁, ⟨a, ha⟩, h₂⟩ := hρ
    have hall : ∀ b : Fin (n + 1), .inl b.castSucc ∈ ρ := fun b => by
      by_contra h
      exact hρ' ⟨h₁, ⟨b, h⟩, h₂⟩
    have hlast : .inl (Fin.last _) ∉ ρ := by
      induction a using Fin.lastCases with
      | last => exact ha
      | cast a => exact (ha (hall a)).elim
    have h₀ : .inl (0 : Fin (n + 1)).castSucc ∈ ρ.erase (.inr ()) :=
      Finset.mem_erase.2 ⟨by simp, hall 0⟩
    refine ⟨⟨Finset.insert_nonempty _ _, ⟨Fin.last _, by simpa using hlast⟩, fun _ => by
      simpa using hlast⟩, rfl, ⟨⟨_, h₀⟩, ⟨Fin.last _, fun h => hlast (Finset.mem_of_mem_erase h)⟩,
      fun h => (Finset.notMem_erase _ _ h).elim⟩, ?_, rfl⟩
    rintro ⟨-, ⟨b, hb⟩, -⟩
    exact hb (Finset.mem_erase.2 ⟨by simp, hall b⟩)

variable {n} in
/-- **The two models of the attaching sphere.** -/
theorem exists_sph_susp : ∃ (c : Cls (SphPoly (n + 1)) (Poly (susp' (Sph n))))
    (c' : Cls (Poly (susp' (Sph n))) (SphPoly (n + 1))), c' ⊚ c = one _ ∧ c ⊚ c' = one _ ∧
      ∀ {α γ : Type} {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex γ}
        {ψ : Cls (Poly (susp' (Sph n))) (Poly K)} {j : Cls (Poly K) (Poly L)}, K.faces.Finite →
        (Att (susp (Sph n)) K ψ L j ↔ Att (Sph (n + 1)) K (ψ ⊚ c) L j) := by
  have h₁ := collapsesTo_thickSph n
  have h₂ := collapsesTo_thickSph_susp n
  have key : ∀ {τ : Type} [Finite τ] {T : AbstractSimplicialComplex τ} {e : τ → Fin (n + 2) ⊕ Unit}
      (_ : Function.Injective e) (h : CollapsesTo (thickSph n).toPreAbstractSimplicialComplex
      (T.toPreAbstractSimplicialComplex.map e)), IsSimple T.toPreAbstractSimplicialComplex
      (thickSph n).toPreAbstractSimplicialComplex
      (cls (polyMap e (mapsFaces_of_map_le h.le))) := fun {τ} _ {T} {e} he h =>
    (IsSimple.incl (Set.toFinite _) h).comp (.relabel (Set.toFinite _) e he.injOn)
  have hi₁ : Function.Injective (Sum.inl ∘ Subtype.val : {a : Fin (n + 2) //
      ({a} : Finset (Fin (n + 2))) ∈ bdry Finset.univ} → Fin (n + 2) ⊕ Unit) :=
    Sum.inl_injective.comp Subtype.val_injective
  obtain ⟨d₁, -, h₃, h₄⟩ := (key hi₁ h₁).exists_inv
  obtain ⟨d₂, -, h₅, h₆⟩ := (key (suspVertex_injective n) h₂).exists_inv
  refine ⟨d₂ ⊚ cls (polyMap _ (mapsFaces_of_map_le h₁.le)), d₁ ⊚
    cls (polyMap _ (mapsFaces_of_map_le h₂.le)), ?_, ?_, fun {α γ K L ψ j} hK => ?_⟩
  · rw [comp_assoc, comp_comp_eq h₆, one_comp, h₃]
  · rw [comp_assoc, comp_comp_eq h₄, one_comp, h₅]
  · have h₇ := att_iff_of_collapsesTo (T₁ := susp (Sph n)) (T₂ := thickSph n) (L := L) (j := j)
      (ψ := ψ ⊚ d₂) (suspVertex_injective n) h₂ hK
    rw [comp_assoc, h₅, comp_one] at h₇
    rw [← h₇, ← comp_assoc]
    exact att_iff_of_collapsesTo (T₁ := Sph (n + 1)) (T₂ := thickSph n) hi₁ h₁ hK

end Sphere

end TopComb.SimpleHomotopy
