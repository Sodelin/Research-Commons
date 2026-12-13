// ExactMesh wire: N epsNum epsDen rect2 defect width...
// GNU/Clang C++20 unsigned 128-bit backend. Over-range inputs fail closed.
#include <iostream>
#include <string_view>

__extension__ using Nat = unsigned __int128;
constexpr Nat limit = ~Nat{0};

bool plus(Nat a, Nat b, Nat& out) {
  if (b > limit - a) return false;
  out = a + b;
  return true;
}
bool times(Nat a, Nat b, Nat& out) {
  if (a != 0 && b > limit / a) return false;
  out = a * b;
  return true;
}
bool space(int c) {
  return c == ' ' || c == '\t' || c == '\n' || c == '\v' ||
         c == '\f' || c == '\r';
}
enum class Read { ok, end, invalid, overflow, io };
Read getNat(std::istream& in, Nat& out) {
  const auto eof = std::char_traits<char>::eof();
  int c;
  do { c = in.get(); } while (space(c));
  if (c == eof) return in.bad() || !in.eof() ? Read::io : Read::end;
  Nat value = 0;
  do {
    if (c < '0' || c > '9') return Read::invalid;
    if (!times(value, 10, value) ||
        !plus(value, static_cast<Nat>(c - '0'), value)) return Read::overflow;
    c = in.get();
  } while (c != eof && !space(c));
  if (c == eof && (in.bad() || !in.eof())) return Read::io;
  out = value;
  return Read::ok;
}
const char* readError(Read r) {
  switch (r) {
    case Read::end: return "missing-header";
    case Read::invalid: return "bad-token";
    case Read::overflow: return "overflow";
    case Read::io: return "input-io";
    case Read::ok: return "internal";
  }
  return "internal";
}
int reject(const char* what) {
  std::cout << "REJECT " << what << '\n';
  return 1;
}
int main(int argc, char** argv) {
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);
  const bool requirePass = argc == 2 && std::string_view(argv[1]) == "--require-pass";
  if (argc != 1 && !requirePass) return reject("usage");
  Nat head[5] = {};
  for (Nat& n : head) {
    const Read r = getNat(std::cin, n);
    if (r != Read::ok) return reject(readError(r));
  }
  const Nat n = head[0], en = head[1], ed = head[2],
            rectClaim = head[3], defectClaim = head[4];
  if (n == 0 || ed == 0) return reject("denominator");

  Nat prefix = 0, rect = 0, defect = 0;
  for (;;) {
    Nat w = 0;
    const Read r = getNat(std::cin, w);
    if (r == Read::end) break;
    if (r != Read::ok) return reject(readError(r));
    if (w == 0 || w > n - prefix) return reject("partition");
    Nat rectTerm = 0, defTerm = 0;
    if (!times(prefix, w, rectTerm) || !times(rectTerm, 2, rectTerm) ||
        !plus(rect, rectTerm, rect) || !times(w, w, defTerm) ||
        !plus(defect, defTerm, defect) || !plus(prefix, w, prefix))
      return reject("overflow");
  }
  if (prefix != n) return reject("partition");
  if (rectClaim != rect || defectClaim != defect) return reject("wrong-fields");
  Nat lhs = 0, rhs = 0;
  if (!times(ed, defect, lhs) || !times(en, n, rhs) || !times(rhs, n, rhs))
    return reject("overflow");
  const bool pass = lhs <= rhs;
  std::cout << (pass ? "VALID pass\n" : "VALID fail\n");
  return (!pass && requirePass) ? 2 : 0;
}
