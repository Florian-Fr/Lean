module

public import TopComb.CubeRips.Points
public import TopComb.CubeRips.Induction

/-! # Links at scale one in arXiv:2103.01040

The earlier neighbors are one-bit flips at the positions of the ones.
Distinct neighbors are at distance two, so the link is discrete.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset TauCeti.SetLike PreAbstractSimplicialComplex

variable {n a : ℕ} {x y z : Word n}

private theorem isolated (hy : hammingDist x y = 1) (hz : hammingDist x z = 1)
    (h : hammingDist y z ≤ 1) : y = z := by
  have := distance_eq x y z
  exact eq_of_hammingDist_eq_zero (by omega)

private theorem one_neighbor (hy : Nat.ofBits y < Nat.ofBits x)
    (hd : hammingDist x y ≤ 1) :
    ∃ a ∈ ones x, flip x a 0 = y := by
  have h : Earlier x y := ⟨hy,by omega⟩
  obtain ⟨a,ha,b,hb,he⟩ := h.pair
  have h₀ : 0 ∈ label x y := (mem_label 0).mpr (.inr ⟨rfl,le_antisymm hd h.pos⟩)
  rw [he,mem_insert,mem_singleton] at h₀
  have : b = 0 := by omega
  subst b
  exact ⟨a,ha,label_inj x ((realize ha hb).2.trans he.symm)⟩

private theorem change_one (ha : a ∈ ones x) : changes x (flip x a 0) = {a} := by
  obtain ⟨h,h'⟩ := pos_le ha
  rw [flip_changes h h']
  ext i
  simp only [mem_erase,mem_insert,mem_singleton]
  omega

theorem one_link_faces (x : Word n) (σ : Finset (Word n)) :
    σ ∈ link (initial n (Nat.ofBits x+1) 1) {x} ↔
      ∃ y ∈ (ones x).image (fun a => flip x a 0), σ = {y} := by
  rw [mem_link_last]
  constructor
  · rintro ⟨hn,h,hd⟩
    obtain ⟨y,hy⟩ := hn
    have d (z : Word n) (hz : z ∈ σ) : hammingDist x z = 1 :=
      le_antisymm (h z hz).2 (Earlier.pos ⟨(h z hz).1,(h z hz).2.trans (by decide)⟩)
    refine ⟨y,mem_image.mpr (one_neighbor (h y hy).1 (h y hy).2),
      Subset.antisymm ?_ (singleton_subset_iff.mpr hy)⟩
    exact fun z hz => mem_singleton.mpr (isolated (d z hz) (d y hy) (hd z hz y hy))
  rintro ⟨y,hy,rfl⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  have hl := (realize ha (pos_le ha).1).1.1
  have hd : hammingDist x (flip x a 0) = 1 := by rw [← card_changes,change_one ha,card_singleton]
  simp [hl,hd]

theorem one_link_matching (hx : 0 < Nat.ofBits x) :
    HasSphereMatching (link (initial n (Nat.ofBits x+1) 1) {x}) 0 (#(ones x) - 1) := by
  have hn := (ones_nonempty hx).image (fun a => flip x a 0)
  have hm := point_matching hn (one_link_faces x)
  have he : Set.InjOn (fun a => flip x a 0) ↑(ones x) := by
    intro i hi j hj h
    apply singleton_injective (α := ℕ)
    exact (change_one hi).symm.trans ((congrArg (changes x) h).trans (change_one hj))
  rwa [card_image_iff.mpr he] at hm

end TopComb.CubeRips
