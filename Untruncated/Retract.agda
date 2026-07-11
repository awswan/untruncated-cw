{-# OPTIONS --safe --cubical #-}
{-
  Pointed retracts: the record `A ⊴ B`, smart constructors, the
  composition kit, and preservation by the functors Ω and Susp.
  (overview.md §2.1, §3.1)
-}
module Untruncated.Retract where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Sigma
open import Cubical.Data.Nat
open import Cubical.Homotopy.Loopspace
open import Cubical.HITs.Susp

private
  variable
    ℓ ℓ' ℓ'' : Level
    A : Pointed ℓ
    B : Pointed ℓ'
    C : Pointed ℓ''

record _⊴_ (A : Pointed ℓ) (B : Pointed ℓ') : Type (ℓ-max ℓ ℓ') where
  field
    sec : A →∙ B
    ret : B →∙ A
    isRetract : ret ∘∙ sec ≡ id∙ A

open _⊴_ public

-- the underlying unpointed homotopy of a retract
retPt : (ρ : A ⊴ B) (a : typ A) → fst (ρ .ret) (fst (ρ .sec) a) ≡ a
retPt ρ = funExt⁻ (cong fst (ρ .isRetract))

-- smart constructor from an unpointed homotopy, when A is homogeneous
⊴Homogeneous : (s : A →∙ B) (r : B →∙ A)
             → isHomogeneous A
             → ((a : typ A) → fst r (fst s a) ≡ a)
             → A ⊴ B
⊴Homogeneous s r h H .sec = s
⊴Homogeneous s r h H .ret = r
⊴Homogeneous s r h H .isRetract = →∙Homogeneous≡ h (funExt H)

-- composition kit
⊴-refl : A ⊴ A
⊴-refl {A = A} .sec = id∙ A
⊴-refl {A = A} .ret = id∙ A
⊴-refl {A = A} .isRetract = ∘∙-idˡ (id∙ A)

⊴-trans : A ⊴ B → B ⊴ C → A ⊴ C
⊴-trans ρ τ .sec = τ .sec ∘∙ ρ .sec
⊴-trans ρ τ .ret = ρ .ret ∘∙ τ .ret
⊴-trans {A = A} ρ τ .isRetract =
    ∘∙-assoc (ρ .ret) (τ .ret) (τ .sec ∘∙ ρ .sec)
  ∙ cong (ρ .ret ∘∙_) (sym (∘∙-assoc (τ .ret) (τ .sec) (ρ .sec))
                       ∙ cong (_∘∙ ρ .sec) (τ .isRetract)
                       ∙ ∘∙-idʳ (ρ .sec))
  ∙ ρ .isRetract

-- retracts across pointed equivalences (same universe, via Equiv∙J)
≃∙→⊴ : {A B : Pointed ℓ} → A ≃∙ B → A ⊴ B
≃∙→⊴ {B = B} = Equiv∙J (λ A _ → A ⊴ B) ⊴-refl

≃∙→⊴⁻ : {A B : Pointed ℓ} → B ≃∙ A → A ⊴ B
≃∙→⊴⁻ e = ≃∙→⊴ (invEquiv∙ e)

-- mixed compositions
⊴∘≃∙ : {A : Pointed ℓ} {B C : Pointed ℓ'} → A ⊴ B → B ≃∙ C → A ⊴ C
⊴∘≃∙ ρ e = ⊴-trans ρ (≃∙→⊴ e)

≃∙∘⊴ : {A B : Pointed ℓ} {C : Pointed ℓ'} → A ≃∙ B → B ⊴ C → A ⊴ C
≃∙∘⊴ e ρ = ⊴-trans (≃∙→⊴ e) ρ

-- Ω→ preserves the identity
Ω→id : {A : Pointed ℓ} → Ω→ (id∙ A) ≡ id∙ (Ω A)
Ω→id = →∙Homogeneous≡ (isHomogeneousPath _ _)
  (funExt λ p → doubleCompPath-elim refl p refl
              ∙ sym (rUnit (refl ∙ p))
              ∙ sym (lUnit p))

-- Ω preserves retracts
Ω⊴ : A ⊴ B → Ω A ⊴ Ω B
Ω⊴ ρ .sec = Ω→ (ρ .sec)
Ω⊴ ρ .ret = Ω→ (ρ .ret)
Ω⊴ ρ .isRetract =
    sym (Ω→∘∙ (ρ .ret) (ρ .sec))
  ∙ cong Ω→ (ρ .isRetract)
  ∙ Ω→id

-- iterated loop spaces preserve retracts
Ω^⊴ : (n : ℕ) → A ⊴ B → (Ω^ n) A ⊴ (Ω^ n) B
Ω^⊴ zero ρ = ρ
Ω^⊴ (suc n) ρ = Ω⊴ (Ω^⊴ n ρ)

-- Susp preserves retracts
Susp⊴ : A ⊴ B → Susp∙ (typ A) ⊴ Susp∙ (typ B)
Susp⊴ ρ .sec = suspFun∙ (fst (ρ .sec))
Susp⊴ ρ .ret = suspFun∙ (fst (ρ .ret))
Susp⊴ {A = A} {B = B} ρ .isRetract = ΣPathP (funExt H , sym (rUnit refl))
  where
  H : (x : Susp (typ A))
    → suspFun (fst (ρ .ret)) (suspFun (fst (ρ .sec)) x) ≡ x
  H north = refl
  H south = refl
  H (merid a i) j = merid (retPt ρ a j) i

-- the section of a retract is injective (set-level use in Main)
⊴→inj : (ρ : A ⊴ B) {x y : typ A}
      → fst (ρ .sec) x ≡ fst (ρ .sec) y → x ≡ y
⊴→inj ρ {x} {y} p =
  sym (retPt ρ x) ∙∙ cong (fst (ρ .ret)) p ∙∙ retPt ρ y
