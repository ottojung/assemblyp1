// Exact minimum Hamming distance after deleting any consecutive w
// coordinates from two distinct oriented circular L-reads.
// O(G^2) time via a sliding maximum of w-window mismatch counts.
#include <algorithm>
#include <cstdint>
#include <deque>
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
  if (argc != 3) { std::cerr<<"usage: deleted_interval_distance L w < plain-DNA\n"; return 2; }
  const int L=std::stoi(argv[1]), w=std::stoi(argv[2]);
  std::string s; std::cin>>s; const int G=s.size();
  if (G<2 || L<1 || L>G || w<0 || w>L ||
      s.find_first_not_of("ACGT")!=std::string::npos) return 2;
  const std::string circular=s+s;
  int best=L-w, dmin=L;
  std::vector<int> prefix(G+L+1), win(G+L+1), q(G+L+1);
  // d and G-d give the same set of unordered read comparisons.
  for (int d=1; d<=G/2; ++d) {
    prefix[0]=0;
    for (int i=0;i<G+L;++i) {
      int a=i<G?i:i-G;
      prefix[i+1]=prefix[i]+(s[a]!=circular[a+d]);
    }
    for(int j=0;j<G+L-w;++j) win[j]=prefix[j+w]-prefix[j];
    int left=0,right=0;
    for(int j=0;j<G+L-w;++j) {
      while(left<right && win[q[right-1]]<=win[j]) --right;
      q[right++]=j;
      const int i=j-(L-w);
      if(i<0) continue;
      while(left<right && q[left]<i) ++left;
      if(i>=G) break;
      const int total=prefix[i+L]-prefix[i];
      dmin=std::min(dmin,total);
      best=std::min(best,total-win[q[left]]);
    }
  }
  std::cout<<"minimum_distance "<<dmin<<"\ndeleted_interval_distance "<<best<<"\n";
}
