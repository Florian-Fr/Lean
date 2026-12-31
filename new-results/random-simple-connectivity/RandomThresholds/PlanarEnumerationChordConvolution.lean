import RandomThresholds.PlanarEnumerationTwoChordCount
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

def RootedDiskSizeClass (V : Type) [LinearOrder V] (m n : ℕ) :=
  {q : RootedDiskClass V m // diskClassInterior q=n}

instance finiteRootedDiskSizeClass (m n : ℕ) : Finite (RootedDiskSizeClass V m n) :=
  inferInstanceAs (Finite {q : RootedDiskClass V m // diskClassInterior q=n})

noncomputable def rootedDiskCount (V : Type) [LinearOrder V] [Finite V] (m n : ℕ) : ℕ :=
  Nat.card (RootedDiskSizeClass V m n)

/-- The total interior count partitions the actual product catalogue
into its finite convolution summands. -/
noncomputable def pairSizeEquiv (l r n : ℕ) : TwoChordPairClass V l r n ≃
    Σ i : Fin (n+1), RootedDiskSizeClass V l i.val × RootedDiskSizeClass V r (n-i.val) where
  toFun q := by
    have hsum := q.property
    change diskClassInterior q.val.1+diskClassInterior q.val.2=n at hsum
    let i : Fin (n+1) := ⟨diskClassInterior q.val.1,by omega⟩
    exact ⟨i,⟨q.val.1,rfl⟩,⟨q.val.2,by dsimp [i]; omega⟩⟩
  invFun q := by
    have h := q.2.1.property
    have h' := q.2.2.property
    change diskClassInterior q.2.1.val=q.1.val at h
    change diskClassInterior q.2.2.val=n-q.1.val at h'
    refine ⟨(q.2.1.val,q.2.2.val),?_⟩
    change diskClassInterior q.2.1.val+diskClassInterior q.2.2.val=n
    have hh := q.1.isLt
    omega
  left_inv q := by apply Subtype.ext; rfl
  right_inv q := by
    rcases q with ⟨i,⟨p,q⟩⟩
    have h := p.property
    change diskClassInterior p.val=i.val at h
    apply Sigma.ext
    · apply Fin.ext
      exact h
    · rcases i with ⟨i,hi⟩
      rcases p with ⟨p,hp⟩
      rcases q with ⟨q,hq⟩
      change diskClassInterior p=i at hp
      subst i
      rfl

theorem twoChord_convolution {l r n : ℕ} (hsize : n+l+r+5 ≤ Nat.card V) :
    Nat.card (TwoChordParentClass V l r n) =
      ∑ i : Fin (n+1), rootedDiskCount V l i.val * rootedDiskCount V r (n-i.val) := by
  rw [twoChord_card hsize,Nat.card_congr (pairSizeEquiv (V:=V) l r n),Nat.card_sigma]
  simp only [Nat.card_prod,rootedDiskCount]

#print axioms twoChord_convolution
end RandomThresholds.PlanarEnumeration
