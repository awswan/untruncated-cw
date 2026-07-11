{-# OPTIONS --safe --cubical #-}
{-
  Wedge tools: pointed inclusions, the universal property of the wedge
  for pointed maps, the wedge equality principle, pinch maps, the wedge
  functor and preservation of retracts, wedge symmetry.
  (overview.md §2.5(1), §3.3)
-}
module Untruncated.WedgeTools where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge

open import Untruncated.Retract

private
  variable
    ℓ ℓ' ℓ'' : Level
    A A' : Pointed ℓ
    B B' : Pointed ℓ'
    C : Pointed ℓ''

-- pointed inclusions
ι₁ : A →∙ (A ⋁∙ₗ B)
ι₁ = inl , refl

ι₂ : B →∙ (A ⋁∙ₗ B)
ι₂ = inr , sym (push tt)

-- computation rules for the copairing ∨→∙ against the inclusions
∨→∙-ι₁ : (f : A →∙ C) (g : B →∙ C) → ∨→∙ f g ∘∙ ι₁ ≡ f
∨→∙-ι₁ f g = ΣPathP (refl , sym (lUnit (snd f)))

∨→∙-ι₂ : (f : A →∙ C) (g : B →∙ C) → ∨→∙ f g ∘∙ ι₂ ≡ g
∨→∙-ι₂ f g = ΣPathP (refl ,
    cong (_∙ snd f) (symDistr (snd f) (sym (snd g)))
  ∙ sym (assoc (snd g) (sym (snd f)) (snd f))
  ∙ cong (snd g ∙_) (lCancel (snd f))
  ∙ sym (rUnit (snd g)))

-- uniqueness: any pointed map out of a wedge is the copairing
-- of its restrictions
∨→∙η : (h : (A ⋁∙ₗ B) →∙ C) → ∨→∙ (h ∘∙ ι₁) (h ∘∙ ι₂) ≡ h
∨→∙η {A = A} {B = B} {C = C} h = ΣPathP (funExt Heq , sym (lUnit (snd h)))
  where
  h∙ = snd h
  P = cong (fst h) (push tt)

  pushEq : (refl ∙ h∙) ∙ sym (cong (fst h) (sym (push tt)) ∙ h∙) ≡ P
  pushEq =
      cong ((refl ∙ h∙) ∙_) (symDistr (sym P) h∙)
    ∙ cong (_∙ (sym h∙ ∙ P)) (sym (lUnit h∙))
    ∙ assoc h∙ (sym h∙) P
    ∙ cong (_∙ P) (rCancel h∙)
    ∙ sym (lUnit P)

  Heq : (x : A ⋁ B) → ((h ∘∙ ι₁) ∨→ (h ∘∙ ι₂)) x ≡ fst h x
  Heq (inl x) = refl
  Heq (inr x) = refl
  Heq (push tt i) j = pushEq j i

-- the wedge equality principle: check on each summand
wedge∙Eq : {f g : (A ⋁∙ₗ B) →∙ C}
         → f ∘∙ ι₁ ≡ g ∘∙ ι₁
         → f ∘∙ ι₂ ≡ g ∘∙ ι₂
         → f ≡ g
wedge∙Eq {f = f} {g = g} p q =
  sym (∨→∙η f) ∙∙ (λ i → ∨→∙ (p i) (q i)) ∙∙ ∨→∙η g

-- pinch maps onto the two summands
pinch₁ : (A ⋁∙ₗ B) →∙ A
pinch₁ {A = A} {B = B} = ∨→∙ (id∙ A) (const∙ B A)

pinch₂ : (A ⋁∙ₗ B) →∙ B
pinch₂ {A = A} {B = B} = ∨→∙ (const∙ A B) (id∙ B)

-- each summand is a pointed retract of the wedge
⊴⋁ₗ : A ⊴ (A ⋁∙ₗ B)
⊴⋁ₗ .sec = ι₁
⊴⋁ₗ .ret = pinch₁
⊴⋁ₗ {A = A} {B = B} .isRetract = ∨→∙-ι₁ (id∙ A) (const∙ B A)

⊴⋁ᵣ : B ⊴ (A ⋁∙ₗ B)
⊴⋁ᵣ .sec = ι₂
⊴⋁ᵣ .ret = pinch₂
⊴⋁ᵣ {B = B} {A = A} .isRetract = ∨→∙-ι₂ (const∙ A B) (id∙ B)

-- functorial action on the wedge (defined through the copairing)
∨map : (f : A →∙ A') (g : B →∙ B') → (A ⋁∙ₗ B) →∙ (A' ⋁∙ₗ B')
∨map f g = ∨→∙ (ι₁ ∘∙ f) (ι₂ ∘∙ g)

-- the wedge functor (in the second argument) preserves retracts
⋁⊴ : {A : Pointed ℓ} {B B' : Pointed ℓ'}
   → B ⊴ B' → (A ⋁∙ₗ B) ⊴ (A ⋁∙ₗ B')
⋁⊴ {A = A} ρ .sec = ∨map (id∙ A) (ρ .sec)
⋁⊴ {A = A} ρ .ret = ∨map (id∙ A) (ρ .ret)
⋁⊴ {A = A} {B = B} {B' = B'} ρ .isRetract = wedge∙Eq eq₁ eq₂
  where
  s' = ∨map (id∙ A) (ρ .sec)
  r' = ∨map (id∙ A) (ρ .ret)

  eq₁ : (r' ∘∙ s') ∘∙ ι₁ ≡ id∙ (A ⋁∙ₗ B) ∘∙ ι₁
  eq₁ = ∘∙-assoc r' s' ι₁
      ∙ cong (r' ∘∙_) (∨→∙-ι₁ (ι₁ ∘∙ id∙ A) (ι₂ ∘∙ ρ .sec) ∙ ∘∙-idˡ ι₁)
      ∙ ∨→∙-ι₁ (ι₁ ∘∙ id∙ A) (ι₂ ∘∙ ρ .ret)
      ∙ ∘∙-idˡ ι₁
      ∙ sym (∘∙-idʳ ι₁)

  eq₂ : (r' ∘∙ s') ∘∙ ι₂ ≡ id∙ (A ⋁∙ₗ B) ∘∙ ι₂
  eq₂ = ∘∙-assoc r' s' ι₂
      ∙ cong (r' ∘∙_) (∨→∙-ι₂ (ι₁ ∘∙ id∙ A) (ι₂ ∘∙ ρ .sec))
      ∙ sym (∘∙-assoc r' ι₂ (ρ .sec))
      ∙ cong (_∘∙ ρ .sec) (∨→∙-ι₂ (ι₁ ∘∙ id∙ A) (ι₂ ∘∙ ρ .ret))
      ∙ ∘∙-assoc ι₂ (ρ .ret) (ρ .sec)
      ∙ cong (λ (h : B →∙ B) → ι₂ {A = A} ∘∙ h) (ρ .isRetract)
      ∙ ∘∙-idˡ ι₂
      ∙ sym (∘∙-idʳ ι₂)

-- wedge symmetry, as a pointed equivalence
⋁comm∙ : (A ⋁∙ₗ B) ≃∙ (B ⋁∙ₗ A)
⋁comm∙ = isoToEquiv ⋁-commIso , sym (push tt)
