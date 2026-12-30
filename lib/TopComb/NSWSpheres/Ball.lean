module

public import TopComb.NSWSpheres.Inner
public import TopComb.NSWSpheres.Outer

/-!
# Shellability of the modified join

The sweep priorities determine a shelling, with ties resolved arbitrarily.
The horizontal and coned facets all have size `2d`.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres.Tile

variable {d : ℕ} {x y : Cell d} {i j : Fin d} {n k l : ℤ} {a b : Bool}
    {c : Cell d → Prop} {F G : Tile d}

open PreAbstractSimplicialComplex

/-- The downward closure on the path vertices and the apices. -/
def generated (P : Tile d → Prop) : PreAbstractSimplicialComplex (V d) where
  faces := {σ | σ.Nonempty ∧ ∃ F, P F ∧ σ ⊆ F.face}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, F, hf, hs⟩
    exact ⟨hne, fun _ h g => ⟨g, F, hf, h.trans hs⟩⟩

theorem generated_iff {P : Tile d → Prop} {σ : Finset (V d)} :
    σ ∈ generated P ↔ σ.Nonempty ∧ ∃ F, P F ∧ σ ⊆ F.face := Iff.rfl

/-- Earlier facets meet the given one inside a ridge on an earlier facet. -/
def Step {β : Type} [LT β] (P : Tile d → Prop) (r : Tile d → β) (G F : Tile d) :=
  ∃ H, P H ∧ r H < r F ∧ ∃ v ∈ F.face, v ∉ G.face ∧ F.face.erase v ⊆ H.face

theorem ball_step (hg : G.Valid n c) (hf : F.Valid n c) (hne : G ≠ F)
    (h : G.key n ≤ F.key n) :
    Step (fun t => t.Valid n c) (key n) G F := by
  by_contra hno
  have hl : Locked n c G F := fun v hv H hh he hs => Classical.byContradiction fun hm =>
    hno ⟨H, hh, he, v, hv, hm, hs⟩
  obtain ⟨i, hm⟩ := meet_of_ne hne h
  rcases hm.late.cases with he | ⟨b, k, he⟩
  · exact edge_step hf hg hm hl he
  generalize hx : F.x = x at he
  subst F
  by_cases ha : After x i b
  · exact after_impossible hf hg hm hl ha hne
  have hb : b = true := by cases b <;> simp [After] at ha ⊢
  subst b
  have hp := (side_valid.mp hf).1.box i
  exact enter_impossible hf hg hm hl (by simp [After] at ha; omega) hne

variable {β : Type} [LinearOrder β] {P : Tile d → Prop} {r : Tile d → β}

private theorem enumerate {α : Type} [Finite α] (f : α → β) :
    ∃ m, ∃ e : Fin m ≃ α, Monotone (f ∘ e) := by
  classical
  let := Fintype.ofFinite α
  let g := Fintype.equivFin α
  let : LinearOrder α := LinearOrder.lift' (fun a => toLex (f a, g a))
    (fun _ _ h => g.injective (congrArg (fun p => (ofLex p).2) h))
  let e := Fintype.orderIsoFinOfCardEq α rfl
  refine ⟨_, e.toEquiv, ?_⟩
  intro i j hij
  have h : toLex (f (e i), g (e i)) ≤ toLex (f (e j), g (e j)) := e.monotone hij
  rcases h.lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.mp h).elim (fun e => e.le) fun e => e.1.le
  exact le_of_eq (congrArg (fun p => (ofLex p).1) h)

theorem of_priority (hd : 1 ≤ d) (hp : {F | P F}.Finite)
    (hs : ∀ G F, P G → P F → G ≠ F → r G ≤ r F → Step P r G F) :
    (generated P).IsShellable (2*d-1) := by
  have : Finite {F // P F} := hp.to_subtype
  obtain ⟨m, e, he⟩ := enumerate (fun t : {F // P F} => r t.val)
  let f (i : Fin m) := (e i).val.face
  have hl (i j : Fin m) (hij : i < j) :
      ∃ k < j, ∃ v ∈ f j, v ∉ f i ∧ (f j).erase v ⊆ f k := by
    have hne : (e i).val ≠ (e j).val :=
      fun h => hij.ne (e.injective (Subtype.ext h))
    obtain ⟨H, hH, hb, v, hv, hn, ht⟩ :=
      hs _ _ (e i).property (e j).property hne (he hij.le)
    obtain ⟨k, hk⟩ := e.surjective ⟨H, hH⟩
    have hkj : k < j := by
      by_contra! h
      have h' : r (e j).val ≤ r (e k).val := he h
      rw [hk] at h'
      exact hb.not_ge h'
    exact ⟨k, hkj, v, hv, hn, by unfold f; rw [hk]; exact ht⟩
  have hi (i j : Fin m) (hij : i < j) : f i ≠ f j := by
    obtain ⟨_, _, _, hv, hn, _⟩ := hl i j hij
    exact fun he => hn (he.symm ▸ hv)
  refine (isShellable_def _ _).mpr ⟨m, f, isShellingOrder_iff_finset.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    simp only [f, card]; omega
  · intro i j hij
    obtain ⟨k, hk, v, hv, hn, ht⟩ := hl i j hij
    have hvk : v ∉ f k := by
      intro h
      have hsub : f j ⊆ f k := by rw [← insert_erase hv]; exact insert_subset h ht
      exact hi k j hk (eq_of_subset_of_card_le hsub (by simp [f, card])).symm
    refine ⟨k, v, hk, hv, ?_, ?_⟩
    · intro u hu
      obtain ⟨hui, huj⟩ := mem_inter.mp hu
      exact mem_inter.mpr ⟨ht (mem_erase.mpr ⟨ne_of_mem_of_not_mem hui hn, huj⟩), huj⟩
    ext u
    simp only [mem_inter, mem_erase]
    exact ⟨fun h => ⟨ne_of_mem_of_not_mem h.1 hvk, h.2⟩,
      fun h => ⟨ht (mem_erase.mpr h), h.2⟩⟩
  ext σ
  change σ ∈ generated P ↔ σ ∈ ofFacets f
  rw [generated_iff, mem_ofFacets_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨T, hT, ht⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨T, hT⟩
    exact ⟨i, by unfold f; rw [hi]; exact ht⟩
  rintro ⟨i, hi⟩
  exact ⟨_, (e i).property, hi⟩

theorem box_finite (d : ℕ) (n : ℤ) : {x : Cell d | Box n x}.Finite :=
  Set.Finite.pi' (t := fun _ : Fin d => Set.Icc 0 n) fun _ => Set.finite_Icc _ _

theorem sides_finite (d : ℕ) (n : ℤ) (s : Set ℤ) (hs : s.Finite) :
    {t : Tile d | ∃ x i b k, t = side x i b k ∧ Box n x ∧ k ∈ s}.Finite := by
  let A := Set.finite_univ (α := Fin d × Bool)
  have q := ((box_finite d n).prod (A.prod hs)).image
    (fun p => side p.1 p.2.1.1 p.2.1.2 p.2.2)
  apply q.subset
  rintro t ⟨x, i, b, k, rfl, hx, hk⟩
  exact ⟨(x, (i, b), k), ⟨hx, Set.mem_univ _, hk⟩, rfl⟩

theorem valid_finite (d : ℕ) (n : ℤ) (c : Cell d → Prop) : {t : Tile d | t.Valid n c}.Finite := by
  refine (((box_finite d n).image plain).union
    (sides_finite d n (Set.Icc 0 (d * (n + 1 : ℤ))) (Set.finite_Icc _ _))).subset ?_
  rintro ⟨x, _ | ⟨i, b, k⟩⟩ h
  · exact .inl ⟨x, (plain_valid.mp h).box, rfl⟩
  have hx := (side_valid.mp h).1
  have hk := hx.band.1
  have hb := hx.band.2
  unfold start at hb
  exact .inr ⟨x, i, b, k, rfl, hx.box, hk, by nlinarith⟩

/-- Proposition 3.2 at the full dimension of arXiv:2305.03186.
The assertion includes every choice of diagonal triangulations. -/
theorem ball_shellable (hd : 1 ≤ d) (n : ℤ) (c : Cell d → Prop) :
    (generated (fun t => t.Valid n c)).IsShellable (2*d-1) :=
  of_priority (r := key n) hd (valid_finite d n c)
    (fun _ _ hg hf he h => ball_step hg hf he h)

end TopComb.NSWSpheres.Tile
