module

public import TopComb.TransformationGroups.OrbitStructure
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Orbit sizes and the comparison modulus

Each conjugacy class of stabilizers contributes one index. The gcd of the
empty family is zero, so congruence on an empty complement means equality.
-/

@[expose] public section

noncomputable section

open Set MulAction TopComb

namespace KushkuleyBalanov

/-- The size of the orbit associated to a conjugacy class of subgroups. -/
def orbitSize {G : Type*} [Group G] (L : OrbitType G) : ℕ := L.out.index

theorem orbitSize_mk {G : Type*} [Group G] (L : Subgroup G) :
    orbitSize (OrbitType.mk L) = L.index := by
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk L))
  exact ((Subgroup.index_map_equiv _ (MulAut.conj g)).symm.trans (congrArg Subgroup.index hg))

/-- Orbit types attained outside N, without repetitions. -/
def orbitTypesOff (G : Type*) [Group G] [Finite G] {X : Type*} [MulAction G X]
    (N : Set X) : Finset (OrbitType G) := (toFinite (orbitTypeOf G '' Nᶜ)).toFinset

/-- The gcd of the orbit sizes outside N. -/
def orbitModulus (G : Type*) [Group G] [Finite G] {X : Type*} [MulAction G X]
    (N : Set X) : ℕ := (orbitTypesOff G N).gcd orbitSize

variable {G X : Type*} [Group G] [Finite G] [MulAction G X] {N : Set X}

theorem mem_orbitTypesOff_iff {L : OrbitType G} :
    L ∈ orbitTypesOff G N ↔ ∃ x ∉ N, orbitTypeOf G x = L :=
  Set.Finite.mem_toFinset _

theorem dvd_orbitModulus_iff {d : ℕ} :
    d ∣ orbitModulus G N ↔ ∀ x ∉ N, d ∣ (stabilizer G x).index := by
  rw [orbitModulus, Finset.dvd_gcd_iff]
  constructor
  · intro h x hx
    rw [← orbitSize_mk]
    exact h _ (mem_orbitTypesOff_iff.mpr ⟨x, hx, rfl⟩)
  · intro h L hL
    obtain ⟨x, hx, rfl⟩ := mem_orbitTypesOff_iff.mp hL
    rw [orbitTypeOf, orbitSize_mk]
    exact h x hx

theorem orbitModulus_dvd (G : Type*) [Group G] [Finite G] {X : Type*} [MulAction G X]
    {N : Set X} {x : X} (hx : x ∉ N) :
    orbitModulus G N ∣ (stabilizer G x).index :=
  dvd_orbitModulus_iff.mp dvd_rfl _ hx

/-- The index attached to a point's orbit type really is the number of
points in its orbit. -/
theorem orbitSize_orbitTypeOf (G : Type*) [Group G] {X : Type*} [MulAction G X] (x : X) :
    orbitSize (orbitTypeOf G x) = Nat.card (orbit G x) := by
  rw [orbitTypeOf, orbitSize_mk, Subgroup.index_eq_card]
  exact (Nat.card_congr (orbitEquivQuotientStabilizer G x)).symm

/-- The empty-complement convention gives equality of degrees. -/
theorem orbitModulus_eq_zero_iff : orbitModulus G N = 0 ↔ N = univ := by
  rw [← zero_dvd_iff, dvd_orbitModulus_iff]
  refine ⟨fun h => eq_univ_of_forall fun x => Classical.byContradiction fun hx =>
    Subgroup.index_ne_zero_of_finite (zero_dvd_iff.mp (h x hx)), ?_⟩
  rintro rfl x hx
  exact (hx (mem_univ x)).elim

/-- For a nonempty free complement the orbit gcd is the group order. -/
theorem orbitModulus_eq_card_of_free (hne : Nᶜ.Nonempty)
    (hf : ∀ x ∉ N, ∀ g : G, g • x = x → g = 1) :
    orbitModulus G N = Nat.card G := by
  have he (x : X) (hx : x ∉ N) : (stabilizer G x).index = Nat.card G := by
    have hb : stabilizer G x = ⊥ :=
      bot_unique fun g hg => Subgroup.mem_bot.mpr (hf x hx g hg)
    rw [hb, Subgroup.index_bot]
  obtain ⟨x, hx⟩ := hne
  exact Nat.dvd_antisymm ((orbitModulus_dvd G (show x ∉ N from hx)).trans (he x hx).dvd)
    (dvd_orbitModulus_iff.mpr fun y hy => (he y hy).symm.dvd)

/-- An equivariant map sending the source complement into the target
complement makes the target modulus divide the source modulus. -/
theorem orbitModulus_dvd_of_equivariant {Y : Type*} [MulAction G Y] {A : Set Y} (f : X → Y)
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (ha : MapsTo f Nᶜ Aᶜ) :
    orbitModulus G A ∣ orbitModulus G N := by
  refine dvd_orbitModulus_iff.mpr fun x hx => ?_
  have hle : stabilizer G x ≤ stabilizer G (f x) := fun g hg =>
    mem_stabilizer_iff.mpr ((hf g x).symm.trans (congrArg f (mem_stabilizer_iff.mp hg)))
  exact (orbitModulus_dvd G (show f x ∉ A from ha hx)).trans (Subgroup.index_dvd_of_le hle)

/-- Collect the signed contributions from coset families of the same orbit
type, allowing a coefficient of zero when a type contributes no pieces. -/
theorem exists_sum_orbitTypesOff {ι : Type*} [Fintype ι] (L : ι → Subgroup G)
    (hL : ∀ i, ∃ x ∉ N, stabilizer G x = L i) (c : ι → ℤ) :
    ∃ a : OrbitType G → ℤ, ∑ i, c i * (L i).index =
      ∑ H ∈ orbitTypesOff G N, a H * (orbitSize H : ℤ) := by
  classical
  let q := fun i => OrbitType.mk (L i)
  have hq (i : ι) (_ : i ∈ Finset.univ) : q i ∈ orbitTypesOff G N := by
    obtain ⟨x, hx, he⟩ := hL i
    exact mem_orbitTypesOff_iff.mpr ⟨x, hx, congrArg OrbitType.mk he⟩
  refine ⟨fun H => ∑ i with q i = H, c i, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to hq]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.mp hi).2, show orbitSize (q i) = _ from orbitSize_mk (L i)]

end KushkuleyBalanov
