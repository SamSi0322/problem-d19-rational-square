// Exact enumeration in characteristic three with independent affine point counts.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using Poly = std::vector<int>;  // coefficients in ascending order

void trim(Poly& f) {
    while (!f.empty() && f.back() == 0) f.pop_back();
}
int pow3(int degree) {
    int result = 1;
    for (int j = 0; j < degree; ++j) result *= 3;
    return result;
}
Poly digits(int n) {
    Poly f;
    while (n) { f.push_back(n % 3); n /= 3; }
    return f;
}
int encode(const Poly& f) {
    int n = 0;
    for (auto it = f.rbegin(); it != f.rend(); ++it) n = 3*n + *it;
    return n;
}
int mod3(int n) { return (n % 3 + 3) % 3; }
Poly product(const Poly& a, const Poly& b) {
    if (a.empty() || b.empty()) return {};
    Poly f(a.size() + b.size() - 1);
    for (unsigned i = 0; i < a.size(); ++i)
        for (unsigned j = 0; j < b.size(); ++j)
            f[i+j] = mod3(f[i+j] + a[i]*b[j]);
    trim(f);
    return f;
}
Poly remainder(Poly f, const Poly& monic) {
    const int n = int(monic.size()) - 1;
    for (int i = int(f.size())-1; i >= n; --i) {
        const int leading = f[i];
        for (int j = 0; j <= n; ++j)
            f[i-n+j] = mod3(f[i-n+j] - leading*monic[j]);
    }
    trim(f);
    return f;
}
struct FiniteField {
    int size;
    std::vector<std::vector<int>> mult;
    std::vector<std::array<int,3>> add_constant;
    std::vector<int> character;
    explicit FiniteField(const Poly& irreducible) :
        size(pow3(int(irreducible.size())-1)), mult(size,std::vector<int>(size)),
        add_constant(size), character(size,-1) {
        for (int a=0; a<size; ++a) {
            for (int c=0; c<3; ++c) add_constant[a][c]=a-a%3+(a+c)%3;
            for (int b=0; b<size; ++b)
                mult[a][b]=encode(remainder(product(digits(a),digits(b)),irreducible));
            character[mult[a][a]]=1;
        }
        character[0]=0;
    }
    int trace(const Poly& f) const {
        // A monic even-degree polynomial gives two points at infinity.
        int trace=-1;
        for (int a=0; a<size; ++a) {
            int value=0;
            for (auto it=f.rbegin(); it!=f.rend(); ++it)
                value=add_constant[mult[value][a]][*it];
            trace-=character[value];
        }
        return trace;
    }
};
Poly weil_polynomial(const Poly& f, int genus, const std::vector<FiniteField>& fields) {
    Poly trace(genus+1), coefficients(genus+1,0);
    coefficients[0]=1;
    for (int k=1; k<=genus; ++k) {
        trace[k]=fields[k-1].trace(f);
        int sum=0;
        for (int j=1; j<=k; ++j) sum+=coefficients[k-j]*trace[j];
        if (sum%k!=0) throw std::runtime_error("nonintegral Newton identity");
        coefficients[k]=-sum/k;
    }
    Poly result(2*genus+1);
    for (int k=0; k<=genus; ++k) {
        result[2*genus-k]=coefficients[k];
        result[k]=pow3(genus-k)*coefficients[k];
    }
    return result;
}
bool has_double_factor(Poly f) {
    // Ordinary integer division by (T^2+3)^2, monic.
    for (int i=int(f.size())-1; i>=4; --i) {
        int a=f[i];
        f[i]=0; f[i-2]-=6*a; f[i-4]-=9*a;
    }
    return std::all_of(f.begin(),f.end(),[](int x){return x==0;});
}
int main() {
    std::vector<std::vector<Poly>> irreducibles(6);
    for (int degree=1; degree<=5; ++degree) {
        for (int k=pow3(degree); k<2*pow3(degree); ++k) {
            Poly f=digits(k);
            bool prime=true;
            for (int d=1; 2*d<=degree; ++d)
                for (const auto& l:irreducibles[d])
                    if (remainder(f,l).empty()) prime=false;
            if (prime) irreducibles[degree].push_back(f);
        }
    }
    std::vector<FiniteField> fields;
    std::vector<Poly> forbidden;
    for (int d=1; d<=5; ++d) {
        fields.emplace_back(irreducibles[d].at(0));
        for (const auto& l:irreducibles[d])
            forbidden.push_back(d%2 ? l : product(l,l));
    }
    int kept=0, hits=0;
    for (int k=pow3(10); k<2*pow3(10); ++k) {
        Poly f=digits(k);
        // Any odd-degree factor in a degree-ten polynomial forces one of degree <=5;
        // any repeated factor has degree <=5 as well.
        if (std::any_of(forbidden.begin(), forbidden.end(),
                        [&f](const Poly& l){return remainder(f,l).empty();})) continue;
        ++kept;
        if (has_double_factor(weil_polynomial(f,4,fields))) ++hits;
    }
    if (kept!=11223 || hits!=0) throw std::runtime_error("genus-four count");
    std::cout << "genus 4: squarefree all-even branch polynomials " << kept
              << "; double supersingular factors " << hits << "\n";
    Poly f(13); f[12]=1; f[4]=1; f[0]=2;
    const Poly q1={2,1,1}, q2={2,2,1}, h={2,0,0,0,2,0,0,0,1};
    if (product(product(q1,q2),h)!=f) throw std::runtime_error("witness factorization");
    for (int d=1; d<=4; ++d) {
        for (const auto& l:irreducibles[d])
            if (remainder(h,l).empty()) throw std::runtime_error("reducible octic");
    }
    for (const auto& linear:irreducibles[1])
        if (remainder(q1,linear).empty() || remainder(q2,linear).empty())
            throw std::runtime_error("reducible quadratic");
    Poly characteristic=weil_polynomial(f,5,fields);
    if (!has_double_factor(characteristic)) throw std::runtime_error("genus-five witness");
    std::cout << "genus 5: x^12+x^4+2, branch degrees 2,2,8; Weil coefficients ascending:";
    for (int c:characteristic) std::cout << ' ' << c;
    std::cout << "\n";
}
