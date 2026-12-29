module

public import TopComb.AlgebraicHelly.ShatterKoszulE1Transfer
public import TopComb.AlgebraicHelly.ShatterKoszulCount

/-! # Persistent transfer of Koszul first-page maps

The source-to-stage diagram consists of restriction cochain maps,
not a sequence of hypothesized rank inequalities. The natural bottom
filtration starts at E₁; its last restriction is the zero subspace.
The rank of the whole source-to-final map is bounded by the sum of
incoming first-page support ranks.
-/

@[expose] public section
noncomputable section
open CategoryTheory Module HomologicalComplex
open TopComb.Leray.ShatterKoszul
universe u v w
namespace TopComb.AlgebraicHelly

/-- The rank bound along a sequence of morphisms of spectral sequences, for the
maps on the first pages themselves: the rank of the composite from the source is
at most the sum of the ranks of the incoming page maps, if the later page of the
source vanishes at the given index. -/
theorem shatter_first_page_rank_le {F : Type u} [Field F] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : ℕ → SpectralSequence (ModuleCat.{v} F) c r₀) (i : κ)
    (hz : ∀ j, ShatterNoOutgoing (E j) i) (φ : ∀ j, E (j+1) ⟶ E j) (n : ℕ)
    (hfinite : ∀ k s (hs : r₀ ≤ s) j, Module.Finite F (((E k).page s hs).X j))
    (source : SpectralSequence (ModuleCat.{v} F) c r₀)
    (hsrc : ShatterNoOutgoing source i) (ψ : source ⟶ E n)
    (hzero : Subsingleton ((source.page (shatterPageNumber r₀ n) (shatterPageNumber_ge _ _)).X i)) :
    finrank F (LinearMap.range ((shatterPersistentComposite
        (V := fun j => ↥(((E j).page r₀ le_rfl).X i))
        (fun j => (((φ j).hom r₀ le_rfl).f i).hom) LinearMap.id n).comp
        ((ψ.hom r₀ le_rfl).f i).hom)) ≤
      ∑ j ∈ Finset.range n, finrank F (LinearMap.range (((φ j).hom r₀ le_rfl).f
          ((c (shatterPageNumber r₀ j)).prev i)).hom) := by
  have : ∀ j, Module.Finite F (((E j).page r₀ le_rfl).X i) := fun j => hfinite j r₀ le_rfl i
  have h := shatter_spectral_transfer_source_rank_mul
    (V := fun j => ↥(((E j).page r₀ le_rfl).X i))
    (A := ↥(((E 0).page r₀ le_rfl).X i)) (B := ↥(((E 0).page r₀ le_rfl).X i))
    E i hz (fun _ => LinearMap.id) φ (fun j => (((φ j).hom r₀ le_rfl).f i).hom)
    (t := 0) LinearMap.id 0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (by rw [LinearMap.ker_id]; exact bot_le) n hfinite
    source hsrc ψ ((ψ.hom r₀ le_rfl).f i).hom LinearMap.id
    (by rw [LinearMap.id_comp, LinearMap.comp_id]) hzero
    (fun _ => by rw [LinearMap.id_comp, LinearMap.comp_id])
  rwa [zero_mul, zero_add] at h
end TopComb.AlgebraicHelly

namespace TopComb.AlgebraicHelly.ShatterRestrictionCochains

variable {ι : Type w} [DecidableEq ι] [Fintype ι] {J : Type w} [DecidableEq J] [Fintype J]
    {F : Type v} [Field F] [CharP F 2]

variable (C : ℕ → ShatterRestrictionCochains.{w,v,w} ι F)
    (f : ∀ j, Hom (C (j+1)) (C j)) (source : ShatterRestrictionCochains.{w,v,w} ι F)
    (b : J → ι → F) (N d : ℕ) (pre : Hom source (C d))

/-- The maps on the final-column E₁ entries along the chain of
cochain-diagram morphisms. -/
def firstPageStage (j : ℕ) :
    (((C (j+1)).koszulSpectralOne b N).page 1).X (0,0) →ₗ[F]
      (((C j).koszulSpectralOne b N).page 1).X (0,0) :=
  (((f j).koszulSpectralOneMap b N).hom 1 le_rfl).f (0,0) |>.hom

/-- The source-to-last composite on final-column first-page entries. -/
def firstPageComposite :
    ((source.koszulSpectralOne b N).page 1).X (0,0) →ₗ[F]
      (((C 0).koszulSpectralOne b N).page 1).X (0,0) :=
  (shatterPersistentComposite (V := fun j => ↥((((C j).koszulSpectralOne b N).page 1).X (0,0)))
    (firstPageStage C f b N) LinearMap.id d).comp
    (((pre.koszulSpectralOneMap b N).hom 1 le_rfl).f (0,0)).hom

/-- The exact rank-transfer bound on the source and stage
Koszul bicomplexes. Only the source later page at (0,0) must vanish.
The entire proof starts at E₁ and includes the r=1 image term. -/
theorem firstPageComposite_rank_le
    (hfinite : ∀ a S q, Module.Finite F (((C a).supportComplex S).homology q))
    (hzero : Subsingleton (((source.koszulSpectralOne b N).page (shatterPageNumber 1 d)
      (shatterPageNumber_ge _ _)).X (0,0))) :
    finrank F (LinearMap.range (firstPageComposite C f source b N d pre)) ≤
      ∑ j ∈ Finset.range d,
        finrank F (LinearMap.range ((((f j).koszulSpectralOneMap b N).hom 1 le_rfl).f
          ((ComplexShape.up' (⟨shatterPageNumber 1 j,1-shatterPageNumber 1 j⟩ : ℤ × ℤ)).prev (0,0))).hom) := by
  unfold firstPageComposite firstPageStage
  exact shatter_first_page_rank_le (fun j => (C j).koszulSpectralOne b N) (0,0)
    (fun j => (C j).koszulSpectralOne_noOutgoing b N)
    (fun j => (f j).koszulSpectralOneMap b N) d
    (fun a r hr i => (C a).koszulSpectralOne_finite_of_support b N (hfinite a) r hr i)
    (source.koszulSpectralOne b N) (source.koszulSpectralOne_noOutgoing b N)
    (pre.koszulSpectralOneMap b N) hzero

/-- The rank bound using only low-order support-map ranks.
The polynomial degree of the incoming column e=j+1 is d-j,
so the relevant supports obey |S|+j ≤ d. -/
theorem firstPageComposite_rank_count_le
    (C : ℕ → ShatterRestrictionCochains.{w,v,w} ι F)
    (f : ∀ j, Hom (C (j+1)) (C j)) (source : ShatterRestrictionCochains.{w,v,w} ι F)
    (b : J → ι → F) (d : ℕ) (pre : Hom source (C d))
    (hfinite : ∀ a S q, Module.Finite F (((C a).supportComplex S).homology q))
    (hzero : Subsingleton (((source.koszulSpectralOne b (d+1)).page (shatterPageNumber 1 d)
      (shatterPageNumber_ge _ _)).X (0,0)))
    (B : ℕ) (hB : ∀ j < d, ∀ S : Finset ι, S.card+j ≤ d →
      finrank F (LinearMap.range (homologyMap ((f j).supportMap S) (j : ℤ)).hom) ≤ B) :
    finrank F (LinearMap.range (firstPageComposite C f source b (d+1) d pre)) ≤
      ∑ j ∈ Finset.range d, (Fintype.card J).choose (j+1) * B * (Fintype.card ι)^(d-j) := by
  classical
  apply (firstPageComposite_rank_le C f source b (d+1) d pre hfinite hzero).trans
  apply Finset.sum_le_sum
  intro j hj
  have hjd := Finset.mem_range.mp hj
  have hp : (ComplexShape.up' (⟨shatterPageNumber 1 j,1-shatterPageNumber 1 j⟩ : ℤ × ℤ)).prev (0,0) =
      (-((j+1 : ℕ) : ℤ),(j : ℤ)) := by
    apply ComplexShape.prev_eq'
    change (-((j+1 : ℕ) : ℤ),(j : ℤ)) +
      (shatterPageNumber 1 j,1-shatterPageNumber 1 j) = (0,0)
    apply Prod.ext
    · change -((j+1 : ℕ) : ℤ) + shatterPageNumber 1 j = 0
      rw [shatterPageNumber_eq]; omega
    · change (j : ℤ) + (1-shatterPageNumber 1 j) = 0
      rw [shatterPageNumber_eq]; omega
  let R (i : ℤ × ℤ) := finrank F (LinearMap.range
    ((((f j).koszulSpectralOneMap b (d+1)).hom 1 le_rfl).f i).hom)
  change R _ ≤ _
  rw [hp]
  have hN : j+1+(d-j)=d+1 := by omega
  let : Module.Finite F ((((C (j+1)).linearKoszulBicomplex b (d+1)).filtration.spectralSequence.page 1).X
    (-((j+1 : ℕ) : ℤ),(j : ℤ))) :=
      (C (j+1)).firstPage_finite_of_support b (d+1) _ _ (fun S => hfinite (j+1) S j)
  have hfRange (S : Finset ι) : Module.Finite F (LinearMap.range
      (homologyMap ((f j).supportMap S) (j : ℤ)).hom) := by
    let := hfinite (j+1) S (j : ℤ)
    infer_instance
  have h := firstPageSupport_rank_count_le (f j) b (d+1) (j+1) (d-j) hN (j : ℤ)
    hfRange B (fun S hs => hB j hjd S (by omega))
  exact h

end TopComb.AlgebraicHelly.ShatterRestrictionCochains
