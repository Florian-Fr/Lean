module

public import TopComb.Evasive.FourFifths.ThreeNumeric
public import TopComb.Evasive.FourFifths.ThreeRestriction

@[expose] public section

noncomputable section
open Set TopComb
namespace TopComb.Evasive.FourFifths.Three

def PrimePower (q:ℕ) : Prop := ∃ p t:ℕ,p.Prime ∧ 0<t ∧ q=p^t

theorem primePower_two_le {q:ℕ} (h:PrimePower q) : 2≤q := by
  obtain ⟨p,t,hp,ht,rfl⟩:=h
  exact hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos ht)

def CutFiveInput : Prop :=
  ∀ (V:Type) [Fintype V] (f:GraphProperty V) (d q:ℕ),
    DecidesWithin f d → PrimePower q →
    5*q≤Fintype.card V → Fintype.card V≤6*q → d<10*q^2 →
    ∀ T:Set V,T.ncard=q → f.value (cross T Tᶜ)=false

theorem arithmetic_three_prime_powers_of_five (eqFive:EqualFiveInput) (cutFive:CutFiveInput)
    {V:Type} [Fintype V] (f:GraphProperty V) {n a s c η k:ℕ}
    (hn:Fintype.card V=n) (hf:DecidesWithin f k)
    (ha:PrimePower a) (hs:PrimePower s) (hc:PrimePower c)
    (hN:n+η=a+s+c) (hη:η≤1) (ha5:5*a≤n) (ha6:n≤6*a) (hs5:5*s≤n) (hs6:n≤6*s) :
    min (10*a^2) (min (10*s^2) (W n c)) ≤ k := by
  by_contra! hk
  rw [lt_min_iff,lt_min_iff] at hk
  obtain ⟨hka,hks,hkc⟩:=hk
  obtain ⟨p,t,hp,ht,hcp⟩:=hc
  have hn' : Nat.card V=n := Nat.card_eq_fintype_card.trans hn
  have hsmall : ∀ T:Set V,T.ncard≤5*a → f.value (clique T)=false ∧ f.dual.value (clique T)=false := by
    intro T hT
    exact ⟨boundary_small_of_equal eqFive f hf ha (hn ▸ ha5) hka T hT,
      boundary_small_of_equal eqFive f.dual hf.dual ha (hn ▸ ha5) hka T hT⟩
  have hcutA : ∀ T:Set V,T.ncard=a → f.value (cross T Tᶜ)=false :=
    cutFive V f k a hf ha (hn ▸ ha5) (hn ▸ ha6) hka
  have hcutS : ∀ T:Set V,T.ncard=s → f.dual.value (cross T Tᶜ)=false :=
    cutFive V f.dual k s hf.dual hs (hn ▸ hs5) (hn ▸ hs6) hks
  exact arithmetic_core f hf hn' (primePower_two_le ha) (primePower_two_le hs) hη hN ha5 ha6 hs5 hs6 hp ht.ne' hcp hkc hsmall hcutA hcutS

theorem prime_as_power {p:ℕ} (hp:p.Prime) : PrimePower p := ⟨p,1,hp,by decide,by simp⟩

theorem prime_finite_bound_of_five (eqFive:EqualFiveInput) (cutFive:CutFiveInput) :
    PrimeFiniteBound := by
  intro V _ f n a s c η k hn hf ha hs hc hN hη ha5 ha6 hs5 hs6 hka hks hkc
  have h := arithmetic_three_prime_powers_of_five eqFive cutFive f hn hf
    (prime_as_power ha) (prime_as_power hs) (prime_as_power hc) hN hη ha5 ha6 hs5 hs6
  have he : k<min (10*a^2) (min (10*s^2) (W n c)) := lt_min_iff.mpr ⟨hka,lt_min_iff.mpr ⟨hks,hkc⟩⟩
  omega

end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.primePower_two_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.primePower_two_le
/-- info: 'TopComb.Evasive.FourFifths.Three.arithmetic_three_prime_powers_of_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.arithmetic_three_prime_powers_of_five
/-- info: 'TopComb.Evasive.FourFifths.Three.prime_as_power' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.prime_as_power
/-- info: 'TopComb.Evasive.FourFifths.Three.prime_finite_bound_of_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.prime_finite_bound_of_five
