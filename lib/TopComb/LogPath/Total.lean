module

public import TopComb.LogPath.Correction

/-!
# The total differential and free chain groups

Diagram (13) and Proposition 17 of arXiv:2512.08652v2. The two upper
coordinates of the square vanish by the lift identities. Applying
the injective triangle incidence to the third reduces it to the first two.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution TopComb.BigradedReduction Module

namespace TopComb.LogPath

section Frames

variable {I J X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- A single family of ambient vectors giving the active basis at every grade. -/
structure Frame (S : Grade → Submodule K X) where
  /-- Index set for the ambient vectors. -/
  Label : Type
  /-- First grade of each vector. -/
  birth : Label → Grade
  /-- Ambient representative. -/
  vector : Label → X
  /-- Basis of the subspace at the indicated grade. -/
  basis (s : Grade) : Basis {j // birth j ≤ s} K (S s)
  value (s : Grade) (j : {j // birth j ≤ s}) : (basis s j).val = vector j.val

/-- The coordinate frame of the free module at a given degree. -/
def pieceFrame (d : I → ℤ) (b : I → Grade) (i : ℤ) : Frame (piece d b i) where
  Label := {a // d a = i}
  birth a := b a.val
  vector a := unit a.val
  basis s := (units (available d b i s)).reindex
    { toFun := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
      invFun := fun a => ⟨a.val.val,a.val.property,a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  value _ _ := by unfold PathResolution.piece; erw [Basis.reindex_apply,units_val]; rfl

/-- Split the available indices according to the two summands. -/
def labelsEquiv (b : I → Grade) (c : J → Grade) (s : Grade) :
    ({a // b a ≤ s} ⊕ {a // c a ≤ s}) ≃ {a // Sum.elim b c a ≤ s} where
  toFun
    | .inl a => ⟨.inl a.val,a.property⟩
    | .inr a => ⟨.inr a.val,a.property⟩
  invFun
    | ⟨.inl a,h⟩ => .inl ⟨a,h⟩
    | ⟨.inr a,h⟩ => .inr ⟨a,h⟩
  left_inv := by rintro (a | a) <;> rfl
  right_inv := by rintro ⟨a | a,_⟩ <;> rfl

/-- Combining two free coordinate systems. -/
def Frame.prod {S : Grade → Submodule K X} {T : Grade → Submodule K Y}
    (u : Frame S) (v : Frame T) : Frame (fun s => (S s).prod (T s)) where
  Label := u.Label ⊕ v.Label
  birth := Sum.elim u.birth v.birth
  vector := Sum.elim (fun j => (u.vector j,0)) (fun j => (0,v.vector j))
  basis s := (((u.basis s).prod (v.basis s)).map
    (Submodule.prodEquiv _ _).symm).reindex (labelsEquiv _ _ s)
  value s := by
    rintro ⟨j | j,h⟩
    · rw [Basis.reindex_apply,Basis.map_apply]
      let B := (u.basis s).prod (v.basis s)
      let a : {j // u.birth j ≤ s} := ⟨j,h⟩
      change ((B (.inl a)).1.val,(B (.inl a)).2.val) = (u.vector j,0)
      unfold B
      rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, u.value]
      rfl
    · rw [Basis.reindex_apply,Basis.map_apply]
      let B := (u.basis s).prod (v.basis s)
      let a : {j // v.birth j ≤ s} := ⟨j,h⟩
      change ((B (.inr a)).1.val,(B (.inr a)).2.val) = (0,v.vector j)
      unfold B
      rw [Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,v.value]
      rfl

/-- Free decomposition associated to the graded frame. -/
def Frame.decomposition {F : Chains X} {i : ℤ} (u : Frame (F.space i)) :
    PersistenceModules.IntervalDecomposition (F.group i) fun a => Set.Ici (u.birth a) where
  basis s := u.basis s
  map_basis_of_mem {s t} _ a hs ht :=
    Subtype.ext ((u.value s ⟨a,hs⟩).trans (u.value t ⟨a,ht⟩).symm)
  map_basis_of_notMem h _ hs ht := (ht (le_trans hs h)).elim

end Frames

variable {I : Type} {B : Bifiltration I} (P : B.Selection)

/-- Ambient coordinates for the three summands. -/
abbrev Space (A : Staircase I) := Vec A.Gen × Vec (Edge A) × Vec (Tri A)

/-- Differential of diagram (13). -/
def delta : Space B.shape →ₗ[K] Space B.shape :=
  (P.zeroth.coprod ((p₁ B.shape).coprod 0)).prod
    ((correct P |>.coprod ((first P).coprod (p₂ B.shape))).prod
      ((lift (onGen P)).coprod ((lift (onEdge P)).coprod (lift (onTri P)))))

theorem delta_apply (x : Vec B.shape.Gen) (y : Vec (Edge B.shape)) (z : Vec (Tri B.shape)) :
    delta P (x,y,z) =
      (P.zeroth x + p₁ B.shape y, correct P x + first P y + p₂ B.shape z, lower P x y z) := by
  simp [delta,lower,add_assoc]

theorem delta_square (v : Space B.shape) : delta P (delta P v) = 0 := by
  obtain ⟨x,y,z⟩ := v
  rw [delta_apply,delta_apply]
  have h₁ : P.zeroth (P.zeroth x + p₁ B.shape y) +
      p₁ B.shape (correct P x + first P y + p₂ B.shape z) = 0 := by
    rw [map_add,map_add,map_add,p₁_correct,p₁_first,p₁_p₂,add_zero,twice]
  have h₂ : correct P (P.zeroth x + p₁ B.shape y) +
      first P (correct P x + first P y + p₂ B.shape z) +
      p₂ B.shape (lower P x y z) = 0 := by rw [p₂_lower,twice]
  refine Prod.ext h₁ (Prod.ext h₂ (p₂_injective _ ?_))
  rw [p₂_lower,h₁,h₂,map_zero,map_zero,add_zero]
  rfl

/-- The three summands `Gᵢ ⊕ Rᵢ₋₁ ⊕ Sᵢ₋₂`. -/
def total : Chains (Space B.shape) where
  space i s := (B.shape.generators i s).prod
    ((edges B.shape (i-1) s).prod (triangles B.shape (i-1-1) s))
  mono i _ _ h _ hx := ⟨piece_mono _ _ i h hx.1,piece_mono _ _ (i-1) h hx.2.1,
    piece_mono _ _ (i-1-1) h hx.2.2⟩
  d := delta P
  square := delta_square P
  lowers {i s x} hx := by
    obtain ⟨x,y,z⟩ := x
    rw [delta_apply]
    refine ⟨Submodule.add_mem _ (P.zeroth_mem hx.1) (p₁_mem _ hx.2.1),
      Submodule.add_mem _ (Submodule.add_mem _ (correct_mem _ hx.1)
        (first_mem _ hx.2.1)) (p₂_mem _ hx.2.2),?_⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ((tri_cycles P).lift_mem hx.2.2)
    · rw [show i-1-1-1 = i-3 by omega]
      exact (gen_cycles P).lift_mem hx.1
    · rw [show i-1-1-1 = i-1-2 by omega]
      exact (edge_cycles P).lift_mem hx.2.1

/-- The combined generator, edge and triangle frames. -/
def frame (i : ℤ) : Frame ((total P).space i) :=
  (pieceFrame _ _ i).prod ((pieceFrame _ _ (i-1)).prod (pieceFrame _ _ (i-1-1)))

/-- The augmentation of diagram (25). -/
def augmentation : ChainMap (total P) B.chains where
  map := B.shape.aug.comp (LinearMap.fst _ _ _)
  respects hx := B.shape.aug_mem hx.1
  commutes := by
    rintro ⟨x,y,z⟩
    change B.shape.aug (delta P (x,y,z)).1 = B.chains.d (B.shape.aug x)
    rw [delta_apply, map_add,aug_p₁,add_zero,P.aug_zeroth]

end TopComb.LogPath
