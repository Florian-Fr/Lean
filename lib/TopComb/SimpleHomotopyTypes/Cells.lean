module

public import TopComb.SimpleHomotopyTypes.Attaching
public import TopComb.Connectivity.Polyhedron
import TopComb.Nerve.Gluing

/-!
# Attaching cells

Attaching a cone over the boundary of an `m`-dimensional simplex is attaching an `m`-cell.

* `TopComb.SimpleHomotopy.cone`: the cone over a simplicial complex, and
  `TopComb.SimpleHomotopy.exists_extend_cone`: maps that are homotopic to a constant map extend to
  the cone;
* `TopComb.SimpleHomotopy.Sph`: the boundary of an `m`-dimensional simplex;
* `TopComb.SimpleHomotopy.att_simplex`: adding a face with its boundary in `A` to a complex `A` is
  attaching a cone over its boundary;
* `TopComb.SimpleHomotopy.Att.exists_simplex`: conversely, attaching an `m`-cell is, up to simple
  classes, adding one face;
* `TopComb.SimpleHomotopy.Att.exists_lift`, `TopComb.SimpleHomotopy.Att.isNull_of_isNull`: maps of
  complexes of dimension less than `m` into the result of attaching an `m`-cell come from the
  original complex, and maps of complexes of dimension less than `m - 1` are homotopic to constant
  maps there if they are so in the result.

## References

* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike

namespace TopComb.SimpleHomotopy

/-! ### Cones -/

section Cone

variable {τ : Type} [DecidableEq τ] (T : AbstractSimplicialComplex τ)

/-- The cone over a simplicial complex. -/
def cone : AbstractSimplicialComplex (τ ⊕ Unit) where
  toPreAbstractSimplicialComplex :=
    coneOn (T.toPreAbstractSimplicialComplex.map Sum.inl) (Sum.inr ())
  singleton_mem := by
    rintro (a | ⟨⟩)
    · exact mem_coneOn_iff.2 (.inl (mem_map_iff.2 ⟨{a}, T.singleton_mem a, by simp⟩))
    · exact mem_coneOn_iff.2 (.inr (.inl rfl))

theorem mem_cone {s : Finset (τ ⊕ Unit)} : s ∈ cone T ↔
    s ∈ coneOn (T.toPreAbstractSimplicialComplex.map Sum.inl) (Sum.inr ()) := Iff.rfl

variable {T}

theorem mapsFaces_cone : MapsFaces Sum.inl T.toPreAbstractSimplicialComplex
    (cone T).toPreAbstractSimplicialComplex := fun σ hσ =>
  (mem_cone T).2 (mem_coneOn_iff.2 (.inl (mem_map_iff.2 ⟨σ, hσ, rfl⟩)))

theorem card_le_of_mem_cone {D : ℕ} (hD : ∀ σ ∈ T, σ.card ≤ D) {s : Finset (τ ⊕ Unit)}
    (hs : s ∈ cone T) : s.card ≤ D + 1 := by
  rcases mem_coneOn_iff.1 ((mem_cone T).1 hs) with h | rfl | ⟨ρ, h, rfl⟩
  · obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.1 h
    exact Finset.card_image_le.trans ((hD σ hσ).trans (Nat.le_succ D))
  · simp
  · obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.1 h
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans (hD σ hσ)))

theorem isCone_coneOn {ι : Type*} [DecidableEq ι] (S : PreAbstractSimplicialComplex ι) (v : ι) :
    IsCone (coneOn S v) v where
  apex_mem := mem_coneOn_iff.2 (.inr (.inl rfl))
  insert_mem σ hσ := by
    rcases mem_coneOn_iff.1 hσ with h | rfl | ⟨ρ, h, rfl⟩
    · exact mem_coneOn_iff.2 (.inr (.inr ⟨σ, h, rfl⟩))
    · exact mem_coneOn_iff.2 (.inr (.inl (by simp)))
    · exact mem_coneOn_iff.2 (.inr (.inr ⟨ρ, h, by simp⟩))

instance contractibleSpace_cone :
    ContractibleSpace (Poly (cone T).toPreAbstractSimplicialComplex) :=
  contractibleSpace_poly_top_of_isCone (isCone_coneOn _ _)

/-- A map to a contractible space is homotopic to a constant map. -/
theorem isNull_of_contractibleSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] (φ : Cls X Y) : IsNull φ :=
  one_comp φ ▸ (isNull_cls.2 (id_nullhomotopic Y)).comp_right φ

/-- A map that is homotopic to a constant map extends to the cone. -/
theorem exists_extend_cone {X : Type*} [TopologicalSpace X]
    (f : C(Poly T.toPreAbstractSimplicialComplex, X)) (hf : IsNull (cls f)) :
    ∃ g : C(Poly (cone T).toPreAbstractSimplicialComplex, X),
      g.comp (polyMap Sum.inl mapsFaces_cone) = f := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨H⟩ := (SimpleHomotopy.cls_eq.1 hx).symm
  let M : PreAbstractSimplicialComplex (τ ⊕ Unit) := T.toPreAbstractSimplicialComplex.map Sum.inl
  let A : Set (Poly (cone T).toPreAbstractSimplicialComplex) := {p | p.1.1.support ∈ M}
  let e := relabelHomeomorph T.toPreAbstractSimplicialComplex
    (Function.Embedding.inl : τ ↪ τ ⊕ Unit)
  let q : C(A, Poly T.toPreAbstractSimplicialComplex) :=
    ⟨fun p => e.symm ⟨p.1.1, p.2⟩, e.symm.continuous.comp (by fun_prop)⟩
  have hA : IsClosed A :=
    (isClosed_setOf_support_mem (le_top M)).preimage continuous_subtype_val
  obtain ⟨G, -, hG⟩ := (hasHomotopyExtensionProperty_support_mem M
    (cone T).toPreAbstractSimplicialComplex).exists_extension_of_isClosed hA (.const _ x)
    (H.toContinuousMap.comp ((ContinuousMap.id _).prodMap q)) (fun a => H.apply_zero _)
  refine ⟨G.comp ((ContinuousMap.const _ 1).prodMk (.id _)), ContinuousMap.ext fun p => ?_⟩
  have h₁ : polyMap Sum.inl mapsFaces_cone p ∈ A := by
    change (polyMap Sum.inl mapsFaces_cone p).1.1.support ∈ M
    rw [support_polyMap]
    exact mem_map_iff.2 ⟨_, p.2, rfl⟩
  have h₂ : q ⟨_, h₁⟩ = p := by
    refine e.symm_apply_eq.2 (poly_ext ?_)
    exact (polyMap_val _ (mapsFaces_cone (T := T)) _).trans
      (relabelingHomeomorph_val T.toPreAbstractSimplicialComplex
      (Function.Embedding.inl : τ ↪ τ ⊕ Unit) (le_top _) (le_top _) p).symm
  change G (1, polyMap Sum.inl mapsFaces_cone p) = f p
  rw [hG 1 ⟨_, h₁⟩]
  change H (1, q ⟨_, h₁⟩) = f p
  rw [h₂]
  exact H.apply_one p

end Cone

/-! ### Simplices and their boundaries -/

section Simplex

variable {α : Type} [DecidableEq α]

/-- The complex of all nonempty subsets of a finite set. -/
def simplex {ι : Type*} (σ : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {t | t.Nonempty ∧ t ⊆ σ}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩

/-- The complex of all nonempty proper subsets of a finite set. -/
def bdry {ι : Type*} (σ : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {t | t.Nonempty ∧ t ⊂ σ}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans_ssubset hs.2⟩⟩

theorem mem_simplex {ι : Type*} {σ t : Finset ι} : t ∈ simplex σ ↔ t.Nonempty ∧ t ⊆ σ := Iff.rfl

theorem mem_bdry {ι : Type*} {σ t : Finset ι} : t ∈ bdry σ ↔ t.Nonempty ∧ t ⊂ σ := Iff.rfl

theorem finite_simplex {ι : Type*} (σ : Finset ι) : (simplex σ).faces.Finite :=
  σ.powerset.finite_toSet.subset fun _ h => Finset.mem_coe.2 (Finset.mem_powerset.2 h.2)

theorem mem_sup_simplex {A : PreAbstractSimplicialComplex α} {σ t : Finset α} (h : bdry σ ≤ A)
    (ht : t ∈ A ⊔ simplex σ) : t ∈ A ∨ t = σ := by
  rcases ht with ht | ht
  · exact .inl ht
  · by_cases h' : t = σ
    · exact .inr h'
    · exact .inl (h ⟨ht.1, ht.2.ssubset_of_ne h'⟩)

omit [DecidableEq α] in
theorem bdry_le_simplex (σ : Finset α) : bdry σ ≤ simplex σ := fun _ h => ⟨h.1, h.2.subset⟩

omit [DecidableEq α] in
theorem map_bdry {β : Type*} [DecidableEq β] {e : α → β} (he : Function.Injective e)
    (σ : Finset α) : (bdry σ).map e = bdry (σ.image e) := SetLike.ext fun t => by
  rw [mem_map_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hs.1.image _, (Finset.image_ssubset_image he).2 hs.2⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨s, hs, rfl⟩ := Finset.subset_image_iff.1 h₂.subset
    exact ⟨s, ⟨Finset.image_nonempty.1 h₁, (Finset.image_ssubset_image he).1 h₂⟩, rfl⟩

variable {τ : Type} {T : AbstractSimplicialComplex τ}

/-- **Adding a face is attaching a cone over its boundary.** -/
theorem att_simplex [Finite τ] {A : PreAbstractSimplicialComplex α} (hA : A.faces.Finite)
    {σ : Finset α} (hσ : σ.Nonempty) (hσA : σ ∉ A) (hbd : bdry σ ≤ A) {e : τ → α}
    (he : Function.Injective e) (hT : T.toPreAbstractSimplicialComplex.map e = bdry σ) :
    Att T A (cls (polyMap e (mapsFaces_of_map_le (hT.trans_le hbd)))) (A ⊔ simplex σ)
      (cls (polyIncl le_sup_left)) := by
  classical
  let l : α → α ⊕ Unit := Sum.inl
  have hl : Function.Injective l := Sum.inl_injective
  let w : α ⊕ Unit := .inr ()
  let A' := A.map l
  have hw : ∀ (B : PreAbstractSimplicialComplex α), ({w} : Finset (α ⊕ Unit)) ∉ B.map l :=
    fun B h => by
      have h₁ : () ∈ ({w} : Finset (α ⊕ Unit)).toRight := by simp [w]
      exact Finset.notMem_empty () ((mem_map_inl.1 h).2 ▸ h₁)
  have hT' : T.toPreAbstractSimplicialComplex.map (l ∘ e) = (bdry σ).map l := by
    rw [← hT, map_map]
  have hTA : T.toPreAbstractSimplicialComplex.map (l ∘ e) ≤ A' :=
    hT'.trans_le (map_mono' l hbd)
  have a₁ := att_coneOn (T := T) (finite_faces_map hA l) (hl.comp he) hTA (hw A) rfl
  let B := A ⊔ simplex σ
  have hB : B.faces.Finite := hA.union (finite_simplex σ)
  let N : PreAbstractSimplicialComplex (α ⊕ Unit) := B.map l ⊔ coneOn ((simplex σ).map l) w
  have hsB : (simplex σ).map l ≤ B.map l := map_mono' l le_sup_right
  have hN : N.faces.Finite := finite_sup_coneOn (finite_faces_map hB l) hsB w
  have hwB : ∀ t ∈ B.map l, w ∉ t := fun t ht => notMem_of_singleton_notMem' (hw B) ht
  have hmem : ∀ t, t ∈ coneOn ((simplex σ).map l) w ↔
      t = {w} ∨ (t.Nonempty ∧ t.erase w ⊆ σ.image l) := fun t => by
    rw [mem_coneOn_iff]
    constructor
    · rintro (h | rfl | ⟨ρ, h, rfl⟩)
      · obtain ⟨s, hs, rfl⟩ := mem_map_iff.1 h
        exact .inr ⟨hs.1.image l, (Finset.erase_subset _ _).trans (Finset.image_subset_image hs.2)⟩
      · exact .inl rfl
      · obtain ⟨s, hs, rfl⟩ := mem_map_iff.1 h
        exact .inr ⟨Finset.insert_nonempty _ _, (Finset.erase_insert_subset _ _).trans
          (Finset.image_subset_image hs.2)⟩
    · rintro (h | ⟨h₁, h₂⟩)
      · exact .inr (.inl h)
      · obtain ⟨s, hs, hs'⟩ := Finset.subset_image_iff.1 h₂
        rcases s.eq_empty_or_nonempty with rfl | hs₁
        · rw [Finset.image_empty, eq_comm, Finset.erase_eq_empty_iff] at hs'
          exact .inr (.inl (hs'.resolve_left h₁.ne_empty))
        · have h₃ : s.image l ∈ (simplex σ).map l := mem_map_iff.2 ⟨s, ⟨hs₁, hs⟩, rfl⟩
          by_cases hwt : w ∈ t
          · exact .inr (.inr ⟨_, h₃, by rw [hs', Finset.insert_erase hwt]⟩)
          · rw [Finset.erase_eq_of_notMem hwt] at hs'
            exact .inl (hs' ▸ h₃)
  obtain ⟨a, ha⟩ := hσ
  have hal : l a ≠ w := Sum.inl_ne_inr
  -- the cone over the simplex collapses to the simplex
  have c₁ : CollapsesTo N (B.map l) := by
    refine collapsesTo_of_exists_toggle hN le_sup_left (fun _ => ()) monotone_const
      fun _ _ _ => ⟨l a, fun ρ hρ hρB _ => ?_⟩
    have h₁ := (hmem ρ).1 (hρ.resolve_left hρB)
    have h₂ : w ∈ ρ := by
      by_contra h
      rcases h₁ with h₁ | ⟨h₁, h₃⟩
      · exact h (h₁ ▸ Finset.mem_singleton_self w)
      · rw [Finset.erase_eq_of_notMem h] at h₃
        obtain ⟨s, hs, rfl⟩ := Finset.subset_image_iff.1 h₃
        exact hρB (hsB (mem_map_iff.2 ⟨s, ⟨Finset.image_nonempty.1 h₁, hs⟩, rfl⟩))
    have h₃ : ρ.erase w ⊆ σ.image l := by
      rcases h₁ with rfl | h₁
      · simp
      · exact h₁.2
    have h₄ : w ∈ ρ.erase (l a) := Finset.mem_erase.2 ⟨hal.symm, h₂⟩
    refine ⟨.inr ((hmem _).2 (.inr ⟨Finset.insert_nonempty _ _, ?_⟩)), rfl,
      .inr ((hmem _).2 (.inr ⟨⟨w, h₄⟩, ?_⟩)), fun h => hwB _ h h₄, rfl⟩
    · rw [Finset.erase_insert_of_ne hal]
      exact Finset.insert_subset (Finset.mem_image_of_mem l ha) h₃
    · exact (Finset.erase_subset_erase _ (Finset.erase_subset _ _)).trans h₃
  -- the cone over the simplex collapses to the cone over the boundary
  let Q : PreAbstractSimplicialComplex (α ⊕ Unit) :=
    A' ⊔ coneOn (T.toPreAbstractSimplicialComplex.map (l ∘ e)) w
  have hσN : σ.image l ∈ N := .inl (mem_map_iff.2 ⟨σ, .inr ⟨⟨a, ha⟩, subset_rfl⟩, rfl⟩)
  have hσQ : σ.image l ∉ Q := by
    rintro (h | h)
    · obtain ⟨s, hs, h₁⟩ := mem_map_iff.1 h
      exact hσA (Finset.image_injective hl h₁ ▸ hs)
    · have hwσ : w ∉ σ.image l := by simp [l, w]
      rcases mem_coneOn_iff.1 h with h | h | ⟨ρ, -, h⟩
      · rw [hT', map_bdry hl] at h
        exact h.2.ne rfl
      · exact hwσ (h ▸ Finset.mem_singleton_self w)
      · exact hwσ (h ▸ Finset.mem_insert_self w ρ)
  have hQN : Q ≤ N := by
    refine sup_le ((map_mono' l le_sup_left).trans le_sup_left) (le_trans (fun t ht => ?_)
      le_sup_right)
    rw [hT'] at ht
    rcases mem_coneOn_iff.1 ht with h | h | ⟨ρ, h, h'⟩
    · exact mem_coneOn_iff.2 (.inl (map_mono' l (bdry_le_simplex σ) h))
    · exact mem_coneOn_iff.2 (.inr (.inl h))
    · exact mem_coneOn_iff.2 (.inr (.inr ⟨ρ, map_mono' l (bdry_le_simplex σ) h, h'⟩))
  have hNQ : ∀ t ∈ N, t ∉ Q → t.erase w = σ.image l := fun t ht htQ => by
    have key : ∀ s, s ≠ σ → s.Nonempty → s ⊆ σ → s.image l ∈ T.toPreAbstractSimplicialComplex.map
        (l ∘ e) := fun s hs h₁ h₂ => by
      rw [hT']
      exact mem_map_iff.2 ⟨s, ⟨h₁, h₂.ssubset_of_ne hs⟩, rfl⟩
    rcases ht with ht | ht
    · rw [Finset.erase_eq_of_notMem (hwB t ht)]
      obtain ⟨s, hs, rfl⟩ := mem_map_iff.1 ht
      rcases mem_sup_simplex hbd hs with h | rfl
      · exact (htQ (.inl (mem_map_iff.2 ⟨s, h, rfl⟩))).elim
      · rfl
    · by_contra hne
      refine htQ (.inr (mem_coneOn_iff.2 ?_))
      rcases mem_coneOn_iff.1 ht with h | h | ⟨ρ, h, rfl⟩
      · obtain ⟨s, hs, rfl⟩ := mem_map_iff.1 h
        rw [Finset.erase_eq_of_notMem (hwB _ (hsB h))] at hne
        exact .inl (key s (fun h => hne (h ▸ rfl)) hs.1 hs.2)
      · exact .inr (.inl h)
      · obtain ⟨s, hs, rfl⟩ := mem_map_iff.1 h
        rw [Finset.erase_insert (hwB _ (hsB h))] at hne
        exact .inr (.inr ⟨_, key s (fun h => hne (h ▸ rfl)) hs.1 hs.2, rfl⟩)
  have c₂ : CollapsesTo N Q := by
    refine collapsesTo_of_exists_toggle hN hQN (fun _ => ()) monotone_const
      fun _ _ _ => ⟨w, fun ρ hρ hρQ _ => ?_⟩
    have h := hNQ ρ hρ hρQ
    have h₁ : insert w ρ = insert w (σ.image l) := by rw [← h, Finset.insert_erase_eq_insert]
    refine ⟨?_, rfl, h ▸ hσN, h ▸ hσQ, rfl⟩
    rw [h₁]
    exact .inr (mem_coneOn_iff.2 (.inr (.inr ⟨_, mem_map_iff.2
      ⟨σ, ⟨⟨a, ha⟩, subset_rfl⟩, rfl⟩, rfl⟩)))
  -- comparison
  have r₁ := IsSimple.relabel hA l hl.injOn
  have r₂ := IsSimple.relabel hB l hl.injOn
  have a₂ := a₁.left (ψ := cls (polyMap e (mapsFaces_of_map_le (hT.trans_le hbd)))) r₁
    (cls_polyMap_comp _ _)
  refine a₂.right ((simpleUnder_incl hN c₂ _).trans (.symm ?_))
  have h₁ := (r₂.simpleUnder (cls (polyIncl (le_sup_left : A ≤ B)))).trans
    (simpleUnder_incl hN c₁ _)
  exact h₁


/-- The boundary of an `m`-dimensional simplex. For `m = 0` it is empty. -/
abbrev Sph (m : ℕ) : AbstractSimplicialComplex
    {a : Fin (m + 1) // ({a} : Finset (Fin (m + 1))) ∈ bdry Finset.univ} :=
  PreCx.toCx (bdry Finset.univ)

theorem card_le_of_mem_sph {m : ℕ} {s : Finset {a : Fin (m + 1) //
    ({a} : Finset (Fin (m + 1))) ∈ bdry Finset.univ}} (hs : s ∈ Sph m) : s.card ≤ m := by
  have h := Finset.card_lt_card ((PreCx.mem_toCx _).1 hs).2
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h
  exact Nat.lt_succ_iff.1 h

theorem map_sph {m : ℕ} {e : Fin (m + 1) → α} (he : Function.Injective e) :
    (Sph m).toPreAbstractSimplicialComplex.map (e ∘ Subtype.val) =
      bdry (Finset.univ.image e) := by
  rw [← map_bdry he, ← map_map]
  exact congrArg (·.map e) (PreCx.toCx_map _)

theorem map_sph_le {m : ℕ} {e : Fin (m + 1) → α} {R : PreAbstractSimplicialComplex α}
    (he : Function.Injective e) (h : bdry (Finset.univ.image e) ≤ R) :
    (Sph m).toPreAbstractSimplicialComplex.map (e ∘ Subtype.val) ≤ R := by
  rw [map_sph he]
  exact h

/-- An enumeration of the vertices of a face. -/
theorem exists_enumeration {m : ℕ} {σ : Finset α} (hσ : σ.card = m + 1) :
    ∃ e : Fin (m + 1) → α, Function.Injective e ∧ Finset.univ.image e = σ := by
  refine ⟨fun i => (σ.equivFinOfCardEq hσ).symm i, fun i j h =>
    (σ.equivFinOfCardEq hσ).symm.injective (Subtype.ext h), ?_⟩
  ext a
  refine ⟨fun h => ?_, fun h => Finset.mem_image.2
    ⟨σ.equivFinOfCardEq hσ ⟨a, h⟩, Finset.mem_univ _, by simp⟩⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
  exact Subtype.property _

variable {β γ : Type} {K : PreAbstractSimplicialComplex β} {L : PreAbstractSimplicialComplex γ}

/-- **Attaching a cell is adding a face**, up to simple classes. -/
theorem Att.exists_simplex {m : ℕ} {ψ : Cls (Poly (Sph m).toPreAbstractSimplicialComplex) (Poly K)}
    {j : Cls (Poly K) (Poly L)} (h : Att (Sph m) K ψ L j) :
    ∃ (ρ : Type) (_ : DecidableEq ρ) (R : PreAbstractSimplicialComplex ρ)
      (e : Fin (m + 1) → ρ) (he : Function.Injective e)
      (hbd : bdry (Finset.univ.image e) ≤ R) (κ : Cls (Poly K) (Poly R))
      (μ : Cls (Poly L) (Poly (R ⊔ simplex (Finset.univ.image e)))),
      Finset.univ.image e ∉ R ∧ IsSimple K R κ ∧ IsSimple L _ μ ∧
      μ ⊚ j = cls (polyIncl le_sup_left) ⊚ κ ∧ κ ⊚ ψ =
        cls (polyMap (e ∘ Subtype.val) (mapsFaces_of_map_le (map_sph_le he hbd))) := by
  classical
  obtain ⟨ρ, _, R, v, -, κ, -, e, -, h₂, -, hv, -, hκ, -, he, hs, -, hψ⟩ :=
    exists_literal₂ h.finite ψ ψ
  have hev : ∀ x, e x ≠ v := fun x hx => hv (h₂ (mem_map_iff.2
    ⟨{x}, (Sph m).singleton_mem x, by simp [hx]⟩))
  let e' : Fin (m + 1) → ρ := fun a =>
    if h : ({a} : Finset (Fin (m + 1))) ∈ bdry Finset.univ then e ⟨a, h⟩ else v
  have h₁ : ∀ x, e' x.1 = e x := fun x => dite_eq_left x.2
  have hnot : ∀ a : Fin (m + 1), ({a} : Finset (Fin (m + 1))) ∉ bdry Finset.univ → ∀ b, b = a :=
    fun a ha b => by
      by_contra hab
      refine ha ⟨Finset.singleton_nonempty a, (Finset.subset_univ _).ssubset_of_ne fun h => hab ?_⟩
      exact Finset.mem_singleton.1 (h ▸ Finset.mem_univ b)
  have he' : Function.Injective e' := fun a b hab => by
    by_cases ha : ({a} : Finset (Fin (m + 1))) ∈ bdry Finset.univ
    · by_cases hb : ({b} : Finset (Fin (m + 1))) ∈ bdry Finset.univ
      · rw [h₁ ⟨a, ha⟩, h₁ ⟨b, hb⟩] at hab
        exact congrArg Subtype.val (he hab)
      · exact hnot b hb a
    · exact (hnot a ha b).symm
  have hee : e' ∘ Subtype.val = e := funext h₁
  have hR : Finset.univ.image e' ∉ R := fun h => by
    by_cases ha : ({0} : Finset (Fin (m + 1))) ∈ bdry Finset.univ
    · have hall : ∀ a : Fin (m + 1), ({a} : Finset (Fin (m + 1))) ∈ bdry Finset.univ := fun a => by
        by_contra h
        exact h (hnot a h 0 ▸ ha)
      have h₃ : (Finset.univ.image e') = Finset.univ.image e := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha⟩ => ⟨⟨a, hall a⟩, (h₁ ⟨a, hall a⟩).symm.trans ha⟩,
          fun ⟨a, ha⟩ => ⟨a.1, (h₁ a).trans ha⟩⟩
      have h₄ := ((PreCx.mem_toCx _).1 (hs _ (h₃ ▸ h))).2
      refine h₄.ne (Finset.eq_univ_of_forall fun a => ?_)
      exact Finset.mem_map.2 ⟨⟨a, hall a⟩, Finset.mem_univ _, rfl⟩
    · refine hv (mem_of_subset h (Finset.singleton_subset_iff.2 (Finset.mem_image.2
        ⟨0, Finset.mem_univ _, dite_eq_right ha⟩)) (Finset.singleton_nonempty v))
  have hbd : bdry (Finset.univ.image e') ≤ R := by
    rw [← map_sph he', hee]
    exact h₂
  have hT := map_sph he'
  have a₁ := att_simplex hκ.finite.2 (Finset.univ_nonempty.image e') hR hbd
    (he'.comp Subtype.val_injective) hT
  have hψ' : κ ⊚ ψ = cls (polyMap (e' ∘ Subtype.val) (mapsFaces_of_map_le (map_sph_le he' hbd))) :=
    hψ.trans (congrArg cls (polyMap_congr _ _ fun x _ => (h₁ x).symm))
  rw [← hψ'] at a₁
  obtain ⟨μ, hμ, h₅⟩ := h.simpleUnder hκ a₁
  exact ⟨ρ, inferInstance, R, e', he', hbd, κ, μ, hR, hκ, hμ, h₅, hψ'⟩

/-- A map of a complex of dimension less than the dimension of `σ` can be moved off the interior of
the face `σ`. -/
theorem exists_compress {τ : Type} [Finite τ] {T : AbstractSimplicialComplex τ}
    {R : PreAbstractSimplicialComplex α} {σ : Finset α} (hbd : bdry σ ≤ R)
    (hT : ∀ s ∈ T, s.card < σ.card)
    (g : C(Poly T.toPreAbstractSimplicialComplex, Poly (R ⊔ simplex σ))) :
    ∃ g' : C(Poly T.toPreAbstractSimplicialComplex, Poly R),
      ∀ x, (g' x).1.1.support ⊆ (g x).1.1.support := by
  obtain ⟨r, φ, hφ⟩ := exists_approx g
  have hφR : MapsFaces φ (iter T r) R := fun s hs => by
    refine (mem_sup_simplex hbd (hφ.maps s hs)).resolve_right fun h => ?_
    have h₁ := card_le_of_mem_iter T (D := σ.card - 1) (fun s hs => Nat.le_sub_one_of_lt (hT s hs))
      r hs
    obtain ⟨t, ht⟩ := nonempty_of_mem hs
    have h₂ : 0 < σ.card := h ▸ Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem φ ht⟩
    have h₃ := (h ▸ Finset.card_image_le : σ.card ≤ s.card)
    omega
  refine ⟨(polyMap φ hφR).comp ((iterHomeo T r).symm : C(_, _)), fun x => ?_⟩
  have h := hφ.support_subset ((iterHomeo T r).symm x)
  rw [Homeomorph.apply_symm_apply] at h
  exact h

omit [DecidableEq α] in
theorem cls_eq_of_support_subset {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    {R : PreAbstractSimplicialComplex α} {f g : C(Z, Poly R)}
    (h : ∀ x, (f x).1.1.support ⊆ (g x).1.1.support) : cls f = cls g :=
  SimpleHomotopy.cls_eq.2 (homotopic_of_common_face _ _ fun x => ⟨_, (g x).2, h x, subset_rfl⟩)

variable {m : ℕ} {ψ : Cls (Poly (Sph m).toPreAbstractSimplicialComplex) (Poly K)}
  {j : Cls (Poly K) (Poly L)}

/-- Maps of complexes of dimension less than `m` into the result of attaching an `m`-cell come from
the original complex. -/
theorem Att.exists_lift (h : Att (Sph m) K ψ L j) {τ : Type} [Finite τ]
    {T : AbstractSimplicialComplex τ} (hT : ∀ s ∈ T, s.card ≤ m)
    (θ : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly L)) :
    ∃ θ' : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly K), j ⊚ θ' = θ := by
  obtain ⟨ρ, _, R, e, he, hbd, κ, μ, -, hκ, hμ, h₁, -⟩ := h.exists_simplex
  have := compactSpace_poly (Set.toFinite T.faces)
  obtain ⟨g, hg⟩ := exists_cls (μ ⊚ θ)
  obtain ⟨g', hg'⟩ := exists_compress hbd (fun s hs => by
    rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (hT s hs)) g
  obtain ⟨κ', -, hκ₁, hκ₂⟩ := hκ.exists_inv
  obtain ⟨μ', -, hμ₁, hμ₂⟩ := hμ.exists_inv
  refine ⟨κ' ⊚ cls g', ?_⟩
  have h₂ : cls ((polyIncl le_sup_left).comp g') = cls g := cls_eq_of_support_subset hg'
  rw [← one_comp (j ⊚ κ' ⊚ cls g'), ← hμ₁, comp_assoc, comp_comp_eq h₁, comp_assoc,
    comp_comp_eq hκ₂, one_comp, cls_comp, h₂, hg, comp_comp_eq hμ₁, one_comp]

/-- A map of a complex of dimension less than `m - 1` that is homotopic to a constant map after
attaching an `m`-cell is homotopic to a constant map. -/
theorem Att.isNull_of_isNull (h : Att (Sph m) K ψ L j) (hm : 0 < m) {τ : Type} [Finite τ]
    {T : AbstractSimplicialComplex τ} (hT : ∀ s ∈ T, s.card < m)
    {θ : Cls (Poly T.toPreAbstractSimplicialComplex) (Poly K)} (hθ : IsNull (j ⊚ θ)) :
    IsNull θ := by
  classical
  obtain ⟨ρ, _, R, e, he, hbd, κ, μ, -, hκ, hμ, h₁, -⟩ := h.exists_simplex
  have := compactSpace_poly (Set.toFinite T.faces)
  obtain ⟨κ', -, hκ₁, hκ₂⟩ := hκ.exists_inv
  obtain ⟨f, hf⟩ := exists_cls (κ ⊚ θ)
  have h₂ : IsNull (cls ((polyIncl
      (le_sup_left : R ≤ R ⊔ simplex (Finset.univ.image e))).comp f)) := by
    rw [← cls_comp, hf, ← comp_assoc, ← h₁, comp_assoc]
    exact hθ.comp_left μ
  obtain ⟨g, hg⟩ := exists_extend_cone _ h₂
  obtain ⟨g', hg'⟩ := exists_compress hbd (fun s hs => by
    rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (card_le_of_mem_cone (D := m - 1)
      (fun s hs => Nat.le_sub_one_of_lt (hT s hs)) hs |>.trans (Nat.sub_add_cancel hm).le)) g
  have h₃ : cls (g'.comp (polyMap Sum.inl mapsFaces_cone)) = cls f :=
    cls_eq_of_support_subset fun x => (hg' _).trans
      (congrArg (fun y => y.1.1.support) (DFunLike.congr_fun hg x)).subset
  have h₄ : IsNull (κ ⊚ θ) := by
    rw [← hf, ← h₃, ← cls_comp]
    exact ((isNull_cls.2 (id_nullhomotopic _)).comp_left (cls g')).comp_right _
  have h₅ := h₄.comp_left κ'
  rwa [comp_comp_eq hκ₁, one_comp] at h₅

end Simplex

end TopComb.SimpleHomotopy
